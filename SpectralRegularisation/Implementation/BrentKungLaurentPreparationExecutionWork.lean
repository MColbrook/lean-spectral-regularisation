module

public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationCallsWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPreparationExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
  NLABrentKungLaurentPreparationProgram NLABrentKungLaurentPreparationSetup
  NLABrentKungLaurentPreparationCalls

/-- Reverses the raw monic modulus and executes its formal reciprocal once.
Capacity, inverse table, returned pointers and complete trace are all derived. -/
theorem preparationProgram_correct (radix e source B : ℕ) (hk : 2≤radix)
    (hBefore : source+2*(e+1)≤B) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=0) (hE : s.indices 2800=e)
    (hSource : s.indices 2801=source) (hB : s.indices 2802=B)
    (hWords : ∀ i<e+1,readComplex s.memory source i=M.coeff i) :
    ∃ ticks final,execute (preparationProgram radix) ticks s=some final ∧
      Halted (preparationProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks≤preparationClock radix e ∧ e+1≤capacity e ∧ 0<capacity e ∧ capacity e<2*(e+1) ∧
      final.indices 0=capacity e ∧ final.indices 1=e+1 ∧
      final.indices 16=inverseBase e B ∧ final.indices 17=workspaceEnd radix e B ∧
      (∀ i<capacity e,readComplex final.memory (inverseBase e B) i=
        (NLANewtonReciprocal.inverseApprox M.reverse (Nat.clog 2 (e+1))).coeff i) ∧
      (∀ i<e+1,readComplex final.memory (inverseBase e B) i=
        (NLANewtonDivisionAlgebra.inverseAt M.reverse (e+1)).coeff i) ∧
      (∀ i<e+1,readComplex final.memory B i=M.reverse.coeff i) ∧
      (∀ i<e+1,readComplex final.memory source i=M.coeff i) ∧
      (∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2860≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let args := prepared radix 0 1 initialAssignments s
  have hArgsTrace : execute (preparationProgram radix) (initialAssignments.length+1) s=some args :=
    setup_execution radix 0 1 initialAssignments (by decide) rfl s (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
  obtain ⟨hCount,hInput,hReverseBase,hN,hWB⟩ := initial_values {s with pc := 0}
  have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
  have hArgsWB : args.indices 2821=reciprocalBase e B := by
    change (run initialAssignments {s with pc := 0}).indices 2821=_
    rw [hWB,hE,hB]
  have hArgsN : args.indices 2820=e+1 := hN.trans (congrArg (·+1) hE)
  have hArgsB : args.indices 2802=B :=
    (prepared_index _ _ _ _ _ _ (by simp [initialAssignments,destination])).trans hB
  obtain ⟨reverse,hReverseTrace,hReversePc,hReverseWords,hReverseMemory,hReverseIndices,hReverseRegisters⟩ :=
    reverse_trace radix e source B hBefore M hM hDegree args rfl
      (hCount.trans (congrArg (·+1) hE)) (hInput.trans hSource) (hReverseBase.trans hB)
      (by simpa only [hArgsMemory] using hWords)
  let reciprocalArgs := prepared radix 2 3 reciprocalAssignments reverse
  have hReciprocalArgsTrace : execute (preparationProgram radix) (reciprocalAssignments.length+1) reverse=
      some reciprocalArgs := setup_execution radix 2 3 reciprocalAssignments (by decide) rfl reverse hReversePc
  have hReciprocalArgsMemory : reciprocalArgs.memory=reverse.memory := prepared_memory _ _ _ _ _
  obtain ⟨hMCount,hPrecision,hReversedSource,hReciprocalWork⟩ := reciprocal_values {reverse with pc := 0}
  have hReverseN : reverse.indices 2820=e+1 := (hReverseIndices 2820 (by decide)).trans hArgsN
  have hReverseWB : reverse.indices 2821=reciprocalBase e B := (hReverseIndices 2821 (by decide)).trans hArgsWB
  have hReverseB : reverse.indices 2802=B := (hReverseIndices 2802 (by decide)).trans hArgsB
  obtain ⟨tr,inverse,hInverseTrace,hInversePc,hP,hNP,hPositive,hUpper,hFullInverse,hInverseWords,
      hInverseMemory,hInverseIndices,hInverseRegisters,hInverseClock⟩ :=
    reciprocal_trace radix e B hk M hM hDegree reciprocalArgs rfl
      (hMCount.trans hReverseN) (hPrecision.trans hReverseN) (hReversedSource.trans hReverseB)
      (hReciprocalWork.trans hReverseWB) (by simpa only [hReciprocalArgsMemory] using hReverseWords)
  have hSetupKeep (r : ℕ) (hr : 2800≤r) : reciprocalArgs.indices r=reverse.indices r := by
    apply prepared_index
    simp [reciprocalAssignments,destination]
    omega
  have hInverseN : inverse.indices 2820=e+1 :=
    (hInverseIndices 2820 (by decide)).trans ((hSetupKeep 2820 (by decide)).trans hReverseN)
  have hInverseWB : inverse.indices 2821=reciprocalBase e B :=
    (hInverseIndices 2821 (by decide)).trans ((hSetupKeep 2821 (by decide)).trans hReverseWB)
  let final := prepared radix 4 5 (returnAssignments radix) inverse
  have hReturnTrace : execute (preparationProgram radix) ((returnAssignments radix).length+1) inverse=some final :=
    setup_execution radix 4 5 (returnAssignments radix) (by decide) rfl inverse hInversePc
  have hFinalMemory : final.memory=inverse.memory := prepared_memory _ _ _ _ _
  obtain ⟨hFinalCount,hFinalPrefix,hFinalBase,hFinalEnd,hFinalP⟩ := return_values radix {inverse with pc := 0}
  have hEndLow : reciprocalBase e B≤workspaceEnd radix e B := by unfold workspaceEnd;omega
  have hFrame (x : ℕ) (hx : x<B ∨ workspaceEnd radix e B≤x) : final.memory x=s.memory x := by
    have hR : x<reciprocalBase e B ∨ workspaceEnd radix e B≤x := by
      rcases hx with h|h
      · exact Or.inl (by unfold reciprocalBase;omega)
      · exact Or.inr h
    have hRev : x<B ∨ B+2*(e+1)≤x := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (hEndLow.trans h)
    rw [hFinalMemory,hInverseMemory x hR,hReciprocalArgsMemory,hReverseMemory x hRev,hArgsMemory]
  have hTrace : execute (preparationProgram radix)
      (initialAssignments.length+1+(11*(e+1)+8)+(reciprocalAssignments.length+1)+tr+
        ((returnAssignments radix).length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,hArgsTrace,Option.bind_some,hReverseTrace,
      Option.bind_some,hReciprocalArgsTrace,Option.bind_some,hInverseTrace,Option.bind_some,hReturnTrace]
  refine ⟨_,final,hTrace,root_halted radix final rfl,rfl,?_,hNP,hPositive,hUpper,
    hFinalCount.trans hP,hFinalPrefix.trans hInverseN,?_,?_,?_,?_,?_,?_,hFrame,?_,?_⟩
  · unfold preparationClock
    simp only [initialAssignments,reciprocalAssignments,returnAssignments,List.length_cons,List.length_nil]
    omega
  · change (run (returnAssignments radix) {inverse with pc := 0}).indices 16=inverseBase e B
    rw [hFinalBase,hInverseWB,hP]
    rfl
  · change (run (returnAssignments radix) {inverse with pc := 0}).indices 17=workspaceEnd radix e B
    rw [hFinalEnd,hInverseWB,hP]
    rfl
  · simpa only [hFinalMemory] using hFullInverse
  · simpa only [hFinalMemory] using hInverseWords
  · intro i hi
    have hRe : B+2*i<reciprocalBase e B := by unfold reciprocalBase;omega
    have hIm : B+2*i+1<reciprocalBase e B := by unfold reciprocalBase;omega
    rw [hFinalMemory,NLAPolynomialPadCopy.readComplex_congr B i
      (hInverseMemory _ (Or.inl hRe)) (hInverseMemory _ (Or.inl hIm)),hReciprocalArgsMemory]
    exact hReverseWords i hi
  · intro i hi
    rw [NLAPolynomialPadCopy.readComplex_congr source i
      (hFrame _ (Or.inl (by omega))) (hFrame _ (Or.inl (by omega)))]
    exact hWords i hi
  · intro r hr
    exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans
      ((hInverseIndices r (by omega)).trans ((hSetupKeep r (by omega)).trans
        ((hReverseIndices r (by omega)).trans
          (prepared_index _ _ _ _ _ _ (by simp [initialAssignments,destination];omega)))))
  · intro r hr
    exact (congrFun (prepared_registers radix 4 5 (returnAssignments radix) inverse) r).trans
      ((hInverseRegisters r hr).trans
        ((congrFun (prepared_registers radix 2 3 reciprocalAssignments reverse) r).trans
          ((hReverseRegisters r (by omega)).trans
            (congrFun (prepared_registers radix 0 1 initialAssignments s) r))))

end NLABrentKungLaurentPreparationExecution
