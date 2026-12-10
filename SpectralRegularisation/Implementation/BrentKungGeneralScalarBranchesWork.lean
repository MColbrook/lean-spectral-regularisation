module

public import SpectralRegularisation.Implementation.BrentKungGeneralDispatchWork
public import SpectralRegularisation.Implementation.BrentKungGeneralScalarCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralScalarBranches
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralDispatch

theorem zero_suffix (backend : UniformBackend) (power CB : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 2) (hZero : s.indices 19=1) (hCB : s.indices 17=CB) :
    ∃ final,execute (generalProgram backend power) 16 s=some final ∧
      final.pc=address backend power 8 ∧ final.indices 0=1 ∧ final.indices 16=CB ∧ final.indices 17=CB+2 ∧
      (∀ i<1,readComplex final.memory CB i=(C (0 : ℂ)).coeff i) ∧
      (∀ x,x<CB ∨ CB+2 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) := by
  let chosen:=dispatchResult backend power 3 s
  have hChosenRun:=dispatch_zero backend power s hpc hZero
  let args:=prepared backend power 3 5 zeroAssignments chosen
  have hArgsRun:=setup_execution backend power 3 5 zeroAssignments (by decide) rfl chosen rfl
  have hArgsMem : args.memory=s.memory := (prepared_memory _ _ _ _ _ _).trans rfl
  obtain ⟨hBase,hValue⟩:=zero_values backend power CB chosen (by simpa [chosen,dispatchResult] using hCB)
  obtain ⟨final,hCallRun,hPc,hCount,hOut,hEnd,hWords,hMemory,hIndices,hReals⟩:=
    NLABrentKungGeneralScalarCall.scalar_trace backend power CB 0 args rfl hBase hValue
  refine ⟨final,?_,hPc,hCount,hOut,hEnd,(by simpa only [Nat.cast_zero] using hWords),?_,?_,?_⟩
  · rw [show 16=2+(zeroAssignments.length+1)+10 by rfl,
      execute_add,execute_add,hChosenRun,Option.bind_some,hArgsRun,Option.bind_some,hCallRun]
  · intro x hx
    exact (hMemory x hx).trans (congrFun hArgsMem x)
  · intro i hi
    exact (hIndices i (by omega)).trans
      ((prepared_index backend power 3 5 i zeroAssignments chosen (by simp [zeroAssignments,destination];omega)).trans
        (dispatchResult_indices backend power 3 i s (by omega)))
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun (prepared_registers backend power 3 5 zeroAssignments chosen) i)

theorem one_suffix (backend : UniformBackend) (power CB : ℕ) (s : MachineState)
    (hpc : s.pc=address backend power 2) (hZero : s.indices 19=0) (hDegree : s.indices 1=0) (hCB : s.indices 17=CB) :
    ∃ final,execute (generalProgram backend power) 17 s=some final ∧
      final.pc=address backend power 8 ∧ final.indices 0=1 ∧ final.indices 16=CB ∧ final.indices 17=CB+2 ∧
      (∀ i<1,readComplex final.memory CB i=(C (1 : ℂ)).coeff i) ∧
      (∀ x,x<CB ∨ CB+2 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) := by
  let chosen:=dispatchResult backend power 4 s
  have hChosenRun:=dispatch_one backend power s hpc hZero hDegree
  let args:=prepared backend power 4 5 oneAssignments chosen
  have hArgsRun:=setup_execution backend power 4 5 oneAssignments (by decide) rfl chosen rfl
  have hArgsMem : args.memory=s.memory := (prepared_memory _ _ _ _ _ _).trans rfl
  obtain ⟨hBase,hValue⟩:=one_values backend power CB chosen (by simpa [chosen,dispatchResult] using hCB)
  obtain ⟨final,hCallRun,hPc,hCount,hOut,hEnd,hWords,hMemory,hIndices,hReals⟩:=
    NLABrentKungGeneralScalarCall.scalar_trace backend power CB 1 args rfl hBase hValue
  refine ⟨final,?_,hPc,hCount,hOut,hEnd,(by simpa only [Nat.cast_one] using hWords),?_,?_,?_⟩
  · rw [show 17=3+(oneAssignments.length+1)+10 by rfl,
      execute_add,execute_add,hChosenRun,Option.bind_some,hArgsRun,Option.bind_some,hCallRun]
  · intro x hx
    exact (hMemory x hx).trans (congrFun hArgsMem x)
  · intro i hi
    exact (hIndices i (by omega)).trans
      ((prepared_index backend power 4 5 i oneAssignments chosen (by simp [oneAssignments,destination];omega)).trans
        (dispatchResult_indices backend power 4 i s (by omega)))
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun (prepared_registers backend power 4 5 oneAssignments chosen) i)

end NLABrentKungGeneralScalarBranches
end
