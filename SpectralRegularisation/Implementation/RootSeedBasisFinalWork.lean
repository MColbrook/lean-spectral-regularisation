module

public import SpectralRegularisation.Implementation.RootSeedBasisOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem final_fields (inverseProgram : Program) (s r : MachineState) :
    (finalState inverseProgram s r).memory=r.memory ∧
    (finalState inverseProgram s r).registers=r.registers ∧
    (finalState inverseProgram s r).indices 0=s.indices 0 ∧
    (finalState inverseProgram s r).indices 15=s.indices 15 ∧
    (finalState inverseProgram s r).indices 16=s.indices 16 ∧
    (finalState inverseProgram s r).indices 17=s.indices 17 ∧
    (finalState inverseProgram s r).indices 18=s.indices 18 ∧
    (finalState inverseProgram s r).indices 19=s.indices 19 ∧
    (finalState inverseProgram s r).indices 20=s.indices 20 ∧
    (finalState inverseProgram s r).indices 21=s.indices 21 ∧
    (finalState inverseProgram s r).indices 22=s.indices 22 ∧
    (finalState inverseProgram s r).indices 23=s.indices 23 ∧
    (finalState inverseProgram s r).indices 24=s.indices 24 :=by
  have h:=shiftedFinal_fields (sources inverseProgram) {restoredState s {r with pc:=0} with pc:=0}
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun h.2.2 0).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 15).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 16).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 17).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 18).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 19).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 20).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 21).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 22).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 23).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 24).trans (by simp [restoredState,Function.update_apply])

theorem final_high (inverseProgram : Program) (s r : MachineState) (k : ℕ) (hk : 63100 ≤ k) :
    (finalState inverseProgram s r).indices k=r.indices k :=by
  have h:=shiftedFinal_fields (sources inverseProgram) {restoredState s {r with pc:=0} with pc:=0}
  exact (congrFun h.2.2 k).trans (by
    simp [restoredState,Function.update_apply,show k ≠ 0 by omega,show k ≠ 15 by omega,show k ≠ 16 by omega,show k ≠ 17 by omega,show k ≠ 18 by omega,show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega,show k ≠ 22 by omega,show k ≠ 23 by omega,show k ≠ 24 by omega])

theorem captured_reducedH (s : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) :
    NLARootSeedInitializedMachine.reducedH {run captureAssignments s with pc:=0} pairs=
      NLARootSeedInitializedMachine.reducedH s pairs :=by
  rfl

theorem final_matrix (inverseProgram : Program) {q R : ℕ} {s i j l r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (hD : ChainData q R s i j l r pairs)
    (base : ℕ) (hb : base ∈ [s.indices 16,s.indices 17,s.indices 18,
      s.indices 19,s.indices 20,s.indices 23]) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base
        (finalState inverseProgram s r).memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base j.memory :=by
  have hb' : base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18,
      s.indices 19,s.indices 20,s.indices 23]:=List.mem_cons_of_mem _ hb
  exact (congrArg (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) base)
      (final_fields inverseProgram s r).1).trans
    ((NLARootSeedInverseMachine.matrix_below (s.indices 0) base (s.indices 24) l r
        (hL.matrix_before_c base hb') hD.lower).trans
      (NLARootSeedInitializedMachine.span_matrix (s.indices 0) (s.indices 22)
        (s.indices 0) base j l hD.vector_frame (hL.matrix_separate_y base hb')))

end NLARootSeedBasisMachine
end
