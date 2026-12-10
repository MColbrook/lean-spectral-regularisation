module

public import SpectralRegularisation.Implementation.RootCirclePreparationDataWork

@[expose] public section

/-! The first five actual source executions of forward normalization.
Every local execution and charged return is derived from original words.
The returned sequence proof is an internal composition fact, not a runtime
input to the intended whole preparation endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCirclePreparationPrefix
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootCirclePreparationProgram
  NLARootCirclePreparationData

def prefixSources (radix : ℕ) : List Program := [program (copyAssignments radix),
  NLAPolynomialPadCopy.padCopyProgram,program taylorAssignments,centreProgram,
  NLATaylorTranslationProgram.translationProgram radix]

theorem prefix_correct (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (centre : ℂ) (hDegree : p.natDegree ≤ m)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState)
    (hM : initial.indices 32000=m) (hSource : initial.indices 32002=source)
    (hArena : initial.indices 32003=arena)
    (hCentre : (⟨initial.registers 6100,initial.registers 6101⟩:ℂ)=centre)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,ChainExecution (prefixSources radix) initial ticks final ∧
      ticks ≤ NLATaylorTranslationExecution.clock radix m+19*(m+1)+50 ∧
      Cache radix m source arena final ∧ (taylor centre p).natDegree ≤ m ∧
      (∀ j < m+1,readComplex final.memory arena j=(taylor centre p).coeff j) ∧
      (∀ x,x < arena ∨ workspaceEnd radix m arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,3610 ≤ i → i∉indexScratch → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) ∧
      (∀ i ∈ [6100,6101,6102],final.registers i=initial.registers i) := by
  let r1:=run (copyAssignments radix) {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct (copyAssignments radix) {initial with pc:=0} rfl
  obtain ⟨hCache1,hN1,hM1,hSource1,hArena1⟩:=copy_values radix m source arena {initial with pc:=0} hM hSource hArena
  have hMemory1 : r1.memory=initial.memory := run_memory (copyAssignments radix) {initial with pc:=0}
  have hReals1 : r1.registers=initial.registers := run_reals (copyAssignments radix) {initial with pc:=0}
  obtain ⟨tc,r2,hRun2,hHalt2,hPc2,hCopy,hClock2⟩:=
    NLAPolynomialPadCopy.padCopyProgram_correct (m+1) (m+1) source arena p le_rfl
      (Or.inr (Or.inr hSeparate)) {r1 with pc:=0} rfl hN1 hM1 hSource1 hArena1
      (by simpa only [hMemory1] using hWords)
  have hCache2 : Cache radix m source arena r2 := by
    apply hCache1.transfer
    intro i hi
    apply hCopy.indices
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let r3:=run taylorAssignments {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct taylorAssignments {r2 with pc:=0} rfl
  obtain ⟨hN3,hSource3,hArena3,hCache3⟩:=taylor_values radix m source arena {r2 with pc:=0}
    (hCache2.transfer (fun i _=>rfl))
  have hMemory3 : r3.memory=r2.memory := run_memory taylorAssignments {r2 with pc:=0}
  have hReals3 : r3.registers=r2.registers := run_reals taylorAssignments {r2 with pc:=0}
  have hScalar3 : ∀ i ∈ [6100,6101,6102],r3.registers i=initial.registers i := by
    intro i hi
    have hLow : 1 ≤ i := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    exact (congrFun hReals3 i).trans ((hCopy.registers i hLow).trans (congrFun hReals1 i))
  let r4:=centreResult {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4⟩:=centre_execute {r3 with pc:=0} rfl
  have hFrames4:=real_setup_frames {r3 with pc:=0} r4 (Or.inl rfl)
  have hMemory4 : r4.memory=r3.memory := hFrames4.1
  have hIndices4 : r4.indices=r3.indices := hFrames4.2.1
  have hCache4 : Cache radix m source arena r4 := hCache3.transfer (fun i _=>congrFun hIndices4 i)
  have hN4 : r4.indices 0=m+1 := (congrFun hIndices4 0).trans hN3
  have hSource4 : r4.indices 15=arena := (congrFun hIndices4 15).trans hSource3
  have hArena4 : r4.indices 17=arena+2*(m+1) := (congrFun hIndices4 17).trans hArena3
  have hCentre4 : (⟨r4.registers 0,r4.registers 1⟩:ℂ)=centre := by
    obtain ⟨hRe,hIm⟩:=centre_values {r3 with pc:=0}
    apply Complex.ext
    · exact hRe.trans ((hScalar3 6100 (by simp)).trans (congrArg Complex.re hCentre))
    · exact hIm.trans ((hScalar3 6101 (by simp)).trans (congrArg Complex.im hCentre))
  have hWords4 : ∀ j < m+1,readComplex r4.memory arena j=p.coeff j := by
    intro j hj
    rw [hMemory4,hMemory3]
    exact (hCopy.coefficients j hj).trans (NLANewtonReciprocal.truncate_coeff_below (m+1) p j hj)
  obtain ⟨tt,r5,hRun5,hHalt5,hPc5,hN5,hSource5,hArena5,hDegree5,hWords5,hMemory5,hIndex5,hReal5,hClock5⟩:=
    NLATaylorTranslationExecution.translationProgram_correct radix m arena (arena+2*(m+1)) hRadix
      p centre hDegree le_rfl {r4 with pc:=0} rfl hN4 hSource4 hArena4 hCentre4 hWords4
  have hCache5 : Cache radix m source arena r5 := by
    apply hCache4.transfer
    intro i hi
    apply hIndex5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let ticks:=12+1+(tc+1+(4+1+(2+1+(tt+1+0))))
  have hTrace : ChainExecution (prefixSources radix) initial ticks r5 := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
      (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5 (ChainExecution.nil r5)))))
  have hCopyEnd : arena+2*(m+1) ≤ workspaceEnd radix m arena := by
    unfold workspaceEnd
    nlinarith
  refine ⟨ticks,r5,hTrace,?_,hCache5,hDegree5,hWords5,?_,?_,?_,?_⟩
  · dsimp [ticks]
    omega
  · intro x hx
    have hOutCopy : x < arena ∨ arena+2*(m+1) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (hCopyEnd.trans hx)
    have hOutTaylor : x < arena+2*(m+1) ∨
        NLATaylorTranslationSetup.workspaceEnd radix (m+1) (arena+2*(m+1)) ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (by omega)
      · exact Or.inr (by rw [workspaceEnd_eq];exact hx)
    exact (hMemory5 x hOutCopy hOutTaylor).trans ((congrFun hMemory4 x).trans
      ((congrFun hMemory3 x).trans ((hCopy.memory x hOutCopy).trans (congrFun hMemory1 x))))
  · intro i hi hOut
    exact (hIndex5 i hi).trans ((congrFun hIndices4 i).trans
      ((assignments_index_frame radix taylorAssignments (Or.inr (Or.inl rfl)) {r2 with pc:=0} i hi hOut).trans
      ((hCopy.indices i (by omega)).trans
      (assignments_index_frame radix (copyAssignments radix) (Or.inl rfl) {initial with pc:=0} i hi hOut))))
  · intro i hi
    exact (hReal5 i (by omega)).trans ((hFrames4.2.2.1 i hi).trans
      ((congrFun hReals3 i).trans ((hCopy.registers i (by omega)).trans (congrFun hReals1 i))))
  · intro i hi
    have hLow : 32 ≤ i := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    exact (hReal5 i hLow).trans ((hFrames4.2.2.2 i hi).trans (hScalar3 i hi))

end NLARootCirclePreparationPrefix
end
