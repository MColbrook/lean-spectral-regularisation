module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem final_fields (inverseProgram : Program) (s m : MachineState) :
    (finalState inverseProgram s m).memory=m.memory ∧
    (finalState inverseProgram s m).registers=m.registers ∧
    (finalState inverseProgram s m).indices 0=s.indices 0 ∧
    (finalState inverseProgram s m).indices 15=s.indices 15 ∧
    (finalState inverseProgram s m).indices 16=s.indices 16 ∧
    (finalState inverseProgram s m).indices 17=s.indices 17 ∧
    (finalState inverseProgram s m).indices 18=s.indices 18 ∧
    (finalState inverseProgram s m).indices 19=s.indices 19 ∧
    (finalState inverseProgram s m).indices 20=s.indices 20 ∧
    (finalState inverseProgram s m).indices 21=s.indices 21 ∧
    (finalState inverseProgram s m).indices 22=s.indices 22 ∧
    (finalState inverseProgram s m).indices 23=s.indices 23 ∧
    (finalState inverseProgram s m).indices 24=s.indices 24 ∧
    (finalState inverseProgram s m).indices 25=coefficientBase s ∧
    (finalState inverseProgram s m).indices 26=tableBase s :=by
  have h:=shiftedFinal_fields (sources inverseProgram) {restoredState s {m with pc:=0} with pc:=0}
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · exact (congrFun h.2.2 25).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 26).trans (by simp [restoredState,Function.update_apply])

theorem final_high (inverseProgram : Program) (s m : MachineState) (k : ℕ) (hk : 63100 ≤ k) :
    (finalState inverseProgram s m).indices k=m.indices k :=by
  have h:=shiftedFinal_fields (sources inverseProgram) {restoredState s {m with pc:=0} with pc:=0}
  exact (congrFun h.2.2 k).trans (by
    simp [restoredState,Function.update_apply,show k ≠ 0 by omega,show k ≠ 15 by omega,show k ≠ 16 by omega,show k ≠ 17 by omega,show k ≠ 18 by omega,show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega,show k ≠ 22 by omega,show k ≠ 23 by omega,show k ≠ 24 by omega,show k ≠ 25 by omega,show k ≠ 26 by omega])

theorem final_seed (inverseProgram : Program) {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (hD : ChainData q R s b v m pairs) :
    NLARootSeedBasisMachine.Output q R {run captureAssignments s with pc:=0}
      (finalState inverseProgram s m) pairs :=by
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩:=final_fields inverseProgram s m
  apply seed_post (capture_layout s hL) hD.seed
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [capture_low s 0 (by decide)] using h0
    · simpa only [capture_low s 15 (by decide)] using h15
    · simpa only [capture_low s 16 (by decide)] using h16
    · simpa only [capture_low s 17 (by decide)] using h17
    · simpa only [capture_low s 18 (by decide)] using h18
    · simpa only [capture_low s 19 (by decide)] using h19
    · simpa only [capture_low s 20 (by decide)] using h20
    · simpa only [capture_low s 21 (by decide)] using h21
    · simpa only [capture_low s 22 (by decide)] using h22
    · simpa only [capture_low s 23 (by decide)] using h23
    · simpa only [capture_low s 24 (by decide)] using h24
  · intro addr hScratch
    exact (congrFun hfMem addr).trans (post_memory hL hD addr hScratch)
  · intro k hk
    exact (final_high inverseProgram s m k hk).trans (hD.post_indices k hk)
  · intro k hk
    exact (congrFun hfReal k).trans (hD.post_reals k hk)

theorem coefficient_preserved {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hD : ChainData q R s b v m pairs) :
    NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s) m.memory=
      NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s) v.memory :=by
  funext row
  exact NLARootSeedKrylovMachine.span_read v m (tableBase s) (s.indices 0+1)
    (coefficientBase s) (s.indices 0) hD.monic_frame (Or.inl (by unfold tableBase;omega)) row.val row.isLt

theorem coefficient_final (inverseProgram : Program) {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (hD : ChainData q R s b v m pairs) :
    NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s)
        (finalState inverseProgram s m).memory=
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24)
        (finalState inverseProgram s m).memory).mulVec
      (NLARootSeedBasisMachine.vectorWords (s.indices 0) (s.indices 22)
        (finalState inverseProgram s m).memory) :=by
  have hfMem:=(final_fields inverseProgram s m).1
  have hMemory : ∀addr,
      (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
        NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
      (finalState inverseProgram s m).memory addr=b.memory addr :=by
    intro addr ha
    exact (congrFun hfMem addr).trans (post_memory hL hD addr ha)
  have hM:=matrix_post q R s b (finalState inverseProgram s m) hL hMemory (s.indices 24) (by simp)
  have hYEnd : s.indices 22+2*s.indices 0 ≤ coefficientBase s :=
    last_vector_separation s hL
  have hY:=NLARootSeedBasisMachine.vector_below (s.indices 0) (s.indices 22) (coefficientBase s)
    b (finalState inverseProgram s m) hYEnd (fun addr ha => hMemory addr (Or.inl (by
      rw [fresh_eq s hL];exact ha)))
  rw [hM,hY,hfMem]
  exact (coefficient_preserved hD).trans hD.coefficient_words

end NLARootSeedCharacteristicMachine
end
