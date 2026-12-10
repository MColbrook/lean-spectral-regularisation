module

public import SpectralRegularisation.Implementation.RootCirclePreparationDataWork

@[expose] public section

/-! Actual reciprocal/power/geometric-scale/finish executions for forward
normalization. The enclosing ordinary-input endpoint obtains the translated
coefficient words from its executed copy/Taylor prefix. No power or future
trace is an entry assumption here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCirclePreparationTail
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootCirclePreparationProgram
  NLARootCirclePreparationData NLARootCircleNormalizationMath

def tailSources : List Program := [powerInputProgram,NLAScalarIntegerPower.powerProgram,
  program scaleAssignments,scaleInputProgram,NLAGeometricCoefficientScaleMachine.scaleProgram,
  program finishAssignments]

theorem tail_correct (radix m source arena : ℕ) (p : ℂ[X]) (centre : ℂ) (radius : ℝ)
    (hr : radius≠0) (hDegree : (taylor centre p).natDegree ≤ m) (initial : MachineState)
    (hCache : Cache radix m source arena initial) (hRadius : initial.registers 6102=radius)
    (hWords : ∀ j < m+1,readComplex initial.memory arena j=(taylor centre p).coeff j) :
    ∃ ticks final,ChainExecution tailSources initial ticks final ∧
      ticks ≤ 11*(m+1)+13*Nat.clog 2 (m+1)+36 ∧
      final.indices 32000=m ∧ final.indices 32002=arena ∧
      final.indices 32003=workspaceEnd radix m arena ∧ final.indices 0=m ∧
      final.indices 16=arena ∧ final.indices 17=workspaceEnd radix m arena ∧
      (∀ j < m+1,readComplex final.memory arena j=(normalizedCircle m centre radius p).coeff j) ∧
      final.registers 6103=radius⁻¹ ∧ final.registers 6104=(radius⁻¹)^m ∧
      (∀ x,x < arena ∨ arena+2*(m+1) ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,3610 ≤ i → i∉indexScratch → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) ∧
      (∀ i ∈ [6100,6101,6102],final.registers i=initial.registers i) := by
  let r1:=powerInputResult {initial with pc:=0}
  obtain ⟨hRun1,hHalt1⟩:=powerInput_execute {initial with pc:=0} rfl (by simpa only [hRadius] using hr)
  have hFrames1:=real_setup_frames {initial with pc:=0} r1 (Or.inr (Or.inl rfl))
  have hIndices1 : r1.indices=initial.indices := hFrames1.2.1
  have hCache1 : Cache radix m source arena r1 := hCache.transfer (fun i _=>congrFun hIndices1 i)
  obtain ⟨hInput1,hInv1,hSavedInv1⟩:=powerInput_values m radius {initial with pc:=0} hCache.degree hRadius
  obtain ⟨tp,r2,hRun2,hHalt2,hPc2,hClock2,hPower2,_,_,_,_,hMemory2,hIndex2,hReal2⟩:=
    NLAScalarIntegerPower.powerProgram_correct m {r1 with pc:=0} rfl hInput1
  have hInv1' : r1.registers 5=radius⁻¹ := hInv1
  have hGamma2 : r2.registers 4=(radius⁻¹)^m :=
    hPower2.trans (congrArg (fun x : ℝ=>x^m) hInv1')
  have hRadius2 : r2.registers 6102=radius :=
    (hReal2 6102 (by decide)).trans ((hFrames1.2.2.2 6102 (by simp)).trans hRadius)
  have hCache2 : Cache radix m source arena r2 := by
    apply hCache1.transfer
    intro i hi
    apply hIndex2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let r3:=run scaleAssignments {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct scaleAssignments {r2 with pc:=0} rfl
  obtain ⟨hN3,hSource3,hCache3⟩:=scale_values radix m source arena {r2 with pc:=0}
    (hCache2.transfer (fun i _=>rfl))
  have hMemory3 : r3.memory=r2.memory := run_memory scaleAssignments {r2 with pc:=0}
  have hReals3 : r3.registers=r2.registers := run_reals scaleAssignments {r2 with pc:=0}
  have hGamma3 : r3.registers 4=(radius⁻¹)^m := (congrFun hReals3 4).trans hGamma2
  have hRadius3 : r3.registers 6102=radius := (congrFun hReals3 6102).trans hRadius2
  let r4:=scaleInputResult {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4⟩:=scaleInput_execute {r3 with pc:=0} rfl
  have hFrames4:=real_setup_frames {r3 with pc:=0} r4 (Or.inr (Or.inr rfl))
  have hIndices4 : r4.indices=r3.indices := hFrames4.2.1
  have hCache4 : Cache radix m source arena r4 := hCache3.transfer (fun i _=>congrFun hIndices4 i)
  have hN4 : r4.indices 0=m+1 := (congrFun hIndices4 0).trans hN3
  have hSource4 : r4.indices 15=arena := (congrFun hIndices4 15).trans hSource3
  obtain ⟨hSavedGamma4,hAlpha4,hRho4⟩:=scaleInput_values {r3 with pc:=0}
  have hMemory4 : r4.memory=initial.memory :=
    hFrames4.1.trans (hMemory3.trans (hMemory2.trans hFrames1.1))
  have hWords4 : ∀ j < m+1,readComplex r4.memory arena j=(taylor centre p).coeff j := by
    rw [hMemory4]
    exact hWords
  have hDegreeLT : (taylor centre p).degree<((m+1:ℕ):WithBot ℕ) :=
    lt_of_le_of_lt (taylor centre p).degree_le_natDegree (by exact_mod_cast (show (taylor centre p).natDegree < m+1 by omega))
  obtain ⟨_,r5,hRun5,hHalt5,hPc5,hN5,hCounter5,hSource5,hPower5,hWords5,hMemory5,hIndex5,hReal5⟩:=
    NLAGeometricCoefficientScalePolynomial.scaleProgram_polynomial_correct (m+1) arena
      ((radius⁻¹)^m) radius (taylor centre p) hDegreeLT {r4 with pc:=0} rfl hN4 hSource4
      (hAlpha4.trans hGamma3) (hRho4.trans hRadius3) hWords4
  have hCache5 : Cache radix m source arena r5 := by
    apply hCache4.transfer
    intro i hi
    apply hIndex5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let r6:=run finishAssignments {r5 with pc:=0}
  obtain ⟨hRun6,hHalt6,hPc6⟩:=program_correct finishAssignments {r5 with pc:=0} rfl
  obtain ⟨hM6,hSource6,hArena6,hCount6,hOutput6,hFront6⟩:=finish_values radix m source arena {r5 with pc:=0}
    (hCache5.transfer (fun i _=>rfl))
  have hMemory6 : r6.memory=r5.memory := run_memory finishAssignments {r5 with pc:=0}
  have hReals6 : r6.registers=r5.registers := run_reals finishAssignments {r5 with pc:=0}
  have hInv4 : r4.registers 6103=radius⁻¹ := by
    change (scaleInputResult {r3 with pc:=0}).registers 6103=radius⁻¹
    simp only [scaleInputResult,Function.update_of_ne (by decide : (6103:ℕ)≠9),
      Function.update_of_ne (by decide : (6103:ℕ)≠8),Function.update_of_ne (by decide : (6103:ℕ)≠6104)]
    exact (congrFun hReals3 6103).trans ((hReal2 6103 (by decide)).trans hSavedInv1)
  let ticks:=4+1+(tp+1+(2+1+(3+1+((11*(m+1)+6)+1+(5+1+0)))))
  have hTrace : ChainExecution tailSources initial ticks r6 := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
      (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5
      (ChainExecution.cons _ _ _ _ _ _ _ hRun6 hHalt6 (ChainExecution.nil r6))))))
  refine ⟨ticks,r6,hTrace,?_,hM6,hSource6,hArena6,hCount6,hOutput6,hFront6,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [ticks]
    omega
  · intro j hj
    rw [hMemory6]
    exact hWords5 j hj
  · exact (congrFun hReals6 6103).trans ((hReal5 6103 (by decide)).trans hInv4)
  · exact (congrFun hReals6 6104).trans ((hReal5 6104 (by decide)).trans (hSavedGamma4.trans hGamma3))
  · intro x hx
    exact (congrFun hMemory6 x).trans ((hMemory5 x hx).trans (congrFun hMemory4 x))
  · intro i hi hOut
    exact (assignments_index_frame radix finishAssignments (Or.inr (Or.inr (Or.inr rfl))) {r5 with pc:=0} i hi hOut).trans
      ((hIndex5 i (by omega)).trans ((congrFun hIndices4 i).trans
      ((assignments_index_frame radix scaleAssignments (Or.inr (Or.inr (Or.inl rfl))) {r2 with pc:=0} i hi hOut).trans
      ((hIndex2 i (by omega)).trans (congrFun hIndices1 i)))))
  · intro i hi
    exact (congrFun hReals6 i).trans ((hReal5 i (by omega)).trans ((hFrames4.2.2.1 i hi).trans
      ((congrFun hReals3 i).trans ((hReal2 i (by omega)).trans (hFrames1.2.2.1 i hi)))))
  · intro i hi
    have hLow : 5 ≤ i := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    exact (congrFun hReals6 i).trans ((hReal5 i (by omega)).trans ((hFrames4.2.2.2 i hi).trans
      ((congrFun hReals3 i).trans ((hReal2 i hLow).trans (hFrames1.2.2.2 i hi)))))

end NLARootCirclePreparationTail
end
