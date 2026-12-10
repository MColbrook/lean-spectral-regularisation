module

public import SpectralRegularisation.Implementation.RootSeedReductionChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem final_fields (s k : MachineState) :
    (finalState s k).memory=k.memory ∧ (finalState s k).registers=k.registers ∧
    (finalState s k).indices 0=s.indices 0 ∧
    (finalState s k).indices 15=s.indices 15 ∧
    (finalState s k).indices 16=s.indices 16 ∧
    (finalState s k).indices 17=s.indices 17 ∧
    (finalState s k).indices 18=s.indices 18 ∧
    (finalState s k).indices 19=s.indices 19 ∧
    (finalState s k).indices 20=s.indices 20 ∧
    (finalState s k).indices 21=s.indices 21 ∧
    (finalState s k).indices 22=s.indices 22 :=by
  have h:=shiftedFinal_fields sources {restoredState s {k with pc:=0} with pc:=0}
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun h.2.2 0).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 15).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 16).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 17).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 18).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 19).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 20).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 21).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 22).trans (by simp [restoredState,Function.update_apply])

theorem clip_entry_high (s o : MachineState) (i : ℕ) (hi : 60300 ≤ i) :
    (clipEntryState s o).indices i=o.indices i :=by
  simp [clipEntryState,beforeClipState,Function.update_apply,show i ≠ 0 by omega,
    show i ≠ 15 by omega,show i ≠ 16 by omega,show i ≠ 17 by omega,
    show i ≠ 18 by omega,show i ≠ 19 by omega]

theorem final_high (s k : MachineState) (i : ℕ) (hi : 60300 ≤ i) :
    (finalState s k).indices i=k.indices i :=by
  have h:=shiftedFinal_fields sources {restoredState s {k with pc:=0} with pc:=0}
  exact (congrFun h.2.2 i).trans (by
    simp [restoredState,Function.update_apply,show i ≠ 0 by omega,show i ≠ 15 by omega,
      show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,show i ≠ 19 by omega,
      show i ≠ 20 by omega,show i ≠ 21 by omega,show i ≠ 22 by omega])

end NLARootSeedReductionMachine
end
