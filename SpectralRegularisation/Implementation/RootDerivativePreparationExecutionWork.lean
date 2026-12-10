module

public import SpectralRegularisation.Implementation.RootDerivativePreparationProgramWork

@[expose] public section

/-! Ordinary-input execution of the recursive derivative preparation.
All six source executions and their charged returns are constructed here.
The child root solver has not executed at this endpoint. Its inputs and the
saved parent frame are actual postconditions, rather than supplied tables. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativePreparationExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLARootRecursiveFrames NLARootDerivativePreparationProgram
  NLAUniformMatrixScheduler NLARootSplitNumerics NLARootPrecisionProgram
  NLARootPrecisionDomain NLAHighDerivativeDomain

def preparationClock (m b : ℕ) : ℕ := 80*(m+1)+243+
  13*Nat.clog 2 (precisionB m b+4)+3*Nat.clog 2 (ceilInput (derivativeDegree m) (dilation m))

structure Prepared (m b source arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop where
  degree_arg : final.indices 0=derivativeDegree m
  source_arg : final.indices 15=NLAHighDerivativeSetup.outputBase m arena
  arena_arg : final.indices 17=NLAHighDerivativeSetup.workspaceEnd m arena+18
  stack_top : final.indices 5=NLAHighDerivativeSetup.workspaceEnd m arena+18
  request : final.indices 4500=childExponent m (derivativeDegree m) (dilation m) b
  return_phase : final.indices 33000=1
  fresh_child : NLAHighDerivativeSetup.outputBase m arena+2*(derivativeDegree m+1) ≤ final.indices 17
  monic : (normalizedDerivative p (derivativeOrder m)).Monic
  degree : (normalizedDerivative p (derivativeOrder m)).natDegree=derivativeDegree m
  unit : ∀ z : ℂ,(normalizedDerivative p (derivativeOrder m)).IsRoot z → ‖z‖ ≤ 1
  child_words : ∀ j < derivativeDegree m+1,
    readComplex final.memory (NLAHighDerivativeSetup.outputBase m arena) j=
      (normalizedDerivative p (derivativeOrder m)).coeff j
  parent_words : ∀ j < m+1,readComplex final.memory source j=p.coeff j
  saved_naturals : ∀ i < 16,final.memory (NLAHighDerivativeSetup.workspaceEnd m arena+i)=
    ((savedWords m b source arena (initial.indices 5) (initial.indices 33000) (precisionB m b)
      (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
      (NLAHighDerivativeSetup.workspaceEnd m arena)
      (childExponent m (derivativeDegree m) (dilation m) b)).getD i 0:ℝ)
  saved_eta : final.memory (NLAHighDerivativeSetup.workspaceEnd m arena+16)=
    NLARootRadiusEndpoints.threshold (precisionB m b)
  saved_accuracy : final.memory (NLAHighDerivativeSetup.workspaceEnd m arena+17)=
    derivativeAccuracy m (dilation m) b
  memory_frame : ∀ x,x < arena ∨ NLAHighDerivativeSetup.workspaceEnd m arena+18 ≤ x →
    final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem readComplex_prefix (memory old : ℕ → ℝ) (source n bound : ℕ)
    (hBefore : source+2*n ≤ bound) (hMemory : ∀ x,x < bound → memory x=old x)
    (j : ℕ) (hj : j < n) : readComplex memory source j=readComplex old source j := by
  apply Complex.ext
  · exact hMemory (source+2*j) (by omega)
  · exact hMemory (source+2*j+1) (by omega)

theorem preparationProgram_correct (m b source arena : ℕ) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute preparationProgram ticks initial=some final ∧
      Halted preparationProgram final ∧ final.pc=preparationSize ∧
      ticks ≤ preparationClock m b ∧ Prepared m b source arena p initial final := by
  let r1 := run parentAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct parentAssignments {initial with pc:=0} rfl
  have hCache1 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r1 := by
    simpa only [hM,hBits,hSource,hArena] using parent_cache {initial with pc:=0}
  have hMemory1 : r1.memory=initial.memory := run_memory parentAssignments {initial with pc:=0}
  have hReals1 : r1.registers=initial.registers := run_reals parentAssignments {initial with pc:=0}
  obtain ⟨tp,r2,hRun2,hHalt2,hPc2,hClock2,hN2,hD2,hBase2,hEnd2,
    hM2,hG2,hH2,hL2,hDP2,hScale2,hBits2,hB2,hRequest2,hEta02,hEta2,hAccuracy2,hAccuracyPos2,
    hAdequate2,hMonic2,hDegree2,hUnit2,hWords2,hOriginal2,hMemory2,hIndex2,hReal2⟩:=
    NLARootLargePrecisionExecution.preparationProgram_correct m source arena b hm p hMonic hDegree hUnit
      hSeparate {r1 with pc:=0} rfl
      ((parent_inputs_kept {initial with pc:=0} 0 (by decide)).trans hM)
      ((parent_inputs_kept {initial with pc:=0} 15 (by decide)).trans hSource)
      ((parent_inputs_kept {initial with pc:=0} 17 (by decide)).trans hArena)
      ((parent_inputs_kept {initial with pc:=0} 4500 (by decide)).trans hBits)
      (by simpa only [hMemory1] using hWords)
  have hCache2 : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) r2 := by
    apply parent_cache_transfer _ _ _ _ _ _ r1 r2 hCache1
    intro i hi
    apply hIndex2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  let r3 := run captureAssignments {r2 with pc:=0}
  obtain ⟨hRun3,hHalt3,hPc3⟩:=program_correct captureAssignments {r2 with pc:=0} rfl
  have hSaved3:=capture_words m b source arena (initial.indices 5) (initial.indices 33000)
    (precisionB m b) (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
    (NLAHighDerivativeSetup.workspaceEnd m arena)
    (childExponent m (derivativeDegree m) (dilation m) b) {r2 with pc:=0} hCache2
    hD2 hBase2 hEnd2 hB2 hRequest2
  have hPtr3 : r3.indices 5=NLAHighDerivativeSetup.workspaceEnd m arena :=
    (capture_pointer _ _ _ _ _ _ {r2 with pc:=0} hCache2).trans hEnd2
  have hCache3:=capture_parent_cache _ _ _ _ _ _ {r2 with pc:=0} hCache2
  rcases hCache3 with ⟨_,_,_,_,_,_,hZero3⟩
  have hMemory3 : r3.memory=r2.memory := run_memory captureAssignments {r2 with pc:=0}
  have hReals3 : r3.registers=r2.registers := run_reals captureAssignments {r2 with pc:=0}
  obtain ⟨r4,hRun4,hHalt4,hPc4,hPtr4,hSaved4,hMemory4,hIndex4,hReal4⟩:=
    NLANaturalStackFrames.pushProgram_correct 16 (NLAHighDerivativeSetup.workspaceEnd m arena)
      {r3 with pc:=0} rfl hPtr3
  let r5 := savePrecisionResult {r4 with pc:=0}
  obtain ⟨hRun5,hHalt5⟩:=savePrecision_execute {r4 with pc:=0} rfl
  obtain ⟨hMemory5,hIndex5,hReals5⟩:=savePrecision_frames {r4 with pc:=0}
  have hPtr5 : r5.indices 5=NLAHighDerivativeSetup.workspaceEnd m arena+18 := by
    simpa only [hPtr4,Nat.add_assoc,show 16+2=18 from rfl] using
      (savePrecision_words {r4 with pc:=0}).2.2
  have hZero5 : r5.indices 33310=0 :=
    (hIndex5 33310 (by decide)).trans ((hIndex4 33310 (by decide) (by decide)).trans hZero3)
  let r6 := run childAssignments {r5 with pc:=0}
  obtain ⟨hRun6,hHalt6,hPc6⟩:=program_correct childAssignments {r5 with pc:=0} rfl
  have hMemory6 : r6.memory=r5.memory := run_memory childAssignments {r5 with pc:=0}
  have hReals6 : r6.registers=r5.registers := run_reals childAssignments {r5 with pc:=0}
  obtain ⟨hChildD,hChildRequest,hChildSource,hChildArena,hChildPhase,hChildTop⟩:=
    child_values {r5 with pc:=0} hZero5
  have h15 : r3.indices 15=derivativeDegree m := by simpa [savedWords] using hSaved3 7 (by decide)
  have h16 : r3.indices 16=NLAHighDerivativeSetup.outputBase m arena := by simpa [savedWords] using hSaved3 8 (by decide)
  have h18 : r3.indices 18=childExponent m (derivativeDegree m) (dilation m) b := by
    simpa [savedWords] using hSaved3 10 (by decide)
  have h15' := (hIndex5 15 (by decide)).trans ((hIndex4 15 (by decide) (by decide)).trans h15)
  have h16' := (hIndex5 16 (by decide)).trans ((hIndex4 16 (by decide) (by decide)).trans h16)
  have h18' := (hIndex5 18 (by decide)).trans ((hIndex4 18 (by decide) (by decide)).trans h18)
  let ticks := 7+1+(tp+1+(22+1+(49+1+(5+1+(5+1+0)))))
  have hTrace : ChainExecution preparationSources initial ticks r6 := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
      (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5
      (ChainExecution.cons _ _ _ _ _ _ _ hRun6 hHalt6 (ChainExecution.nil r6))))))
  let final : MachineState := {r6 with pc:=preparationSize}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute preparationProgram ticks initial=some final := by
    simpa only [hInitial] using prepared_trace_executes initial r6 ticks hTrace
  have hFrameBefore : arena ≤ NLAHighDerivativeSetup.workspaceEnd m arena := by
    unfold NLAHighDerivativeSetup.workspaceEnd;omega
  have hFresh : NLAHighDerivativeSetup.outputBase m arena+2*(derivativeDegree m+1) ≤
      NLAHighDerivativeSetup.workspaceEnd m arena := by
    have hd : derivativeDegree m ≤ m := by unfold derivativeDegree;omega
    unfold NLAHighDerivativeSetup.outputBase NLAHighDerivativeSetup.workspaceEnd
    omega
  have hTail : ∀ x,x < NLAHighDerivativeSetup.workspaceEnd m arena → final.memory x=r2.memory x := by
    intro x hx
    exact (congrFun hMemory6 x).trans ((hMemory5 x (Or.inl (by rw [hPtr4];omega))).trans
      ((hMemory4 x (Or.inl hx)).trans (congrFun hMemory3 x)))
  have hEta4 : r4.registers 250=NLARootRadiusEndpoints.threshold (precisionB m b) :=
    (hReal4 250 (by decide)).trans ((congrFun hReals3 250).trans hEta2)
  have hAccuracy4 : r4.registers 251=derivativeAccuracy m (dilation m) b :=
    (hReal4 251 (by decide)).trans ((congrFun hReals3 251).trans hAccuracy2)
  have hEta5 : r5.memory (NLAHighDerivativeSetup.workspaceEnd m arena+16)=
      NLARootRadiusEndpoints.threshold (precisionB m b) := by
    have h:=(savePrecision_words {r4 with pc:=0}).1
    change r5.memory (r4.indices 5)=r4.registers 250 at h
    rw [hPtr4] at h
    exact h.trans hEta4
  have hAccuracy5 : r5.memory (NLAHighDerivativeSetup.workspaceEnd m arena+17)=
      derivativeAccuracy m (dilation m) b := by
    have h:=(savePrecision_words {r4 with pc:=0}).2.1
    change r5.memory (r4.indices 5+1)=r4.registers 251 at h
    simpa only [hPtr4,Nat.add_assoc,show 16+1=17 from rfl,hAccuracy4] using h
  refine ⟨ticks,final,hAll,preparation_halted final rfl,rfl,?_,?_⟩
  · dsimp [ticks,preparationClock]
    omega
  · refine ⟨hChildD.trans h15',hChildSource.trans h16',hChildArena.trans hPtr5,
      hChildTop.trans hPtr5,hChildRequest.trans h18',hChildPhase,?_,
      hMonic2,hDegree2,hUnit2,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [hChildArena,hPtr5]
      omega
    · intro j hj
      exact (readComplex_prefix final.memory r2.memory _ _ _ hFresh hTail j hj).trans (hWords2 j hj)
    · intro j hj
      have hBefore : source+2*(m+1) ≤ NLAHighDerivativeSetup.workspaceEnd m arena := hSeparate.trans hFrameBefore
      exact (readComplex_prefix final.memory r2.memory _ _ _ hBefore hTail j hj).trans (hOriginal2 j hj)
    · intro i hi
      change r6.memory _=_
      rw [hMemory6,hMemory5 _ (Or.inl (by rw [hPtr4];omega)),hSaved4 i hi]
      exact congrArg (fun n : ℕ => (n:ℝ)) (hSaved3 i hi)
    · exact (congrFun hMemory6 _).trans hEta5
    · exact (congrFun hMemory6 _).trans hAccuracy5
    · intro x hx
      have hOut4 : x < NLAHighDerivativeSetup.workspaceEnd m arena ∨
          NLAHighDerivativeSetup.workspaceEnd m arena+16 ≤ x := by rcases hx with hx|hx <;> omega
      have hOut5 : x < r4.indices 5 ∨ r4.indices 5+2 ≤ x := by rw [hPtr4];rcases hx with hx|hx <;> omega
      have hOut2 : x < arena ∨ NLAHighDerivativeSetup.workspaceEnd m arena ≤ x := by rcases hx with hx|hx <;> omega
      exact (congrFun hMemory6 x).trans ((hMemory5 x hOut5).trans ((hMemory4 x hOut4).trans
        ((congrFun hMemory3 x).trans ((hMemory2 x hOut2).trans (congrFun hMemory1 x)))))
    · intro i hi
      exact (child_index_frame {r5 with pc:=0} i hi).trans ((hIndex5 i (by omega)).trans
        ((hIndex4 i (by omega) (by omega)).trans
        ((assignments_index_frame captureAssignments (Or.inr rfl) {r2 with pc:=0} i hi).trans
        ((hIndex2 i (by omega)).trans
        (assignments_index_frame parentAssignments (Or.inl rfl) {initial with pc:=0} i hi)))))
    · intro i hi
      exact (congrFun hReals6 i).trans ((congrFun hReals5 i).trans
        ((hReal4 i (by omega)).trans ((congrFun hReals3 i).trans
        ((hReal2 i (by omega)).trans (congrFun hReals1 i)))))

end NLARootDerivativePreparationExecution
end
