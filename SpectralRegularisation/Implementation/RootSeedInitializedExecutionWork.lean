module

public import SpectralRegularisation.Implementation.RootSeedInitializedMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem initialized_runs (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃(t : ℕ) (f : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      StageRuns sources s t f ∧ t ≤ 700*(s.indices 0+1)^3 ∧ Output s f pairs :=by
  obtain ⟨tp,a,heP,hhP,htP,hA⟩:=preparationProgram_correct s hL hpc
  obtain ⟨tr,r,pairs,heR,hhR,htR,hR⟩:=
    NLARootSeedReductionMachine.reductionProgram_correct (reductionEntryState s a)
      rfl (entry_layout s a hL)
  have heR' : execute NLARootSeedReductionMachine.reductionProgram tr
      {preparedState s a with pc:=0}=some r :=by
    rw [prepared_reset_eq]
    exact heR
  have hc : Cache s r:=reduction_output_cache hA hR
  obtain ⟨heF,hhF⟩:=restore_execute (hc.pc_transfer 0) rfl
  have hNil : StageRuns [] {restoredState s {r with pc:=0} with pc:=0} 0
      {restoredState s {r with pc:=0} with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heF hhF hNil
  have h2:=prepend_runs heR' hhR h3
  have h1:=prepend_runs heP hhP h2
  have hRuns : StageRuns sources s (tp+1+tr+1+9+1) (finalState s r) :=by
    simpa only [sources,finalState,shiftedFinal,List.foldr_cons,List.foldr_nil,
      Nat.add_assoc,Nat.add_zero] using h1
  have htR' : tr ≤ NLARootSeedReductionMachine.reductionClock
      (s.indices 0) (chosenBits (s.indices 0)):=htR
  exact ⟨tp+1+tr+1+9+1,finalState s r,pairs,hRuns,
    initialized_clock_bound _ _ tp tr hA.bit_bound htP htR',chain_output hL hA hR⟩

theorem initializedProgram_correct (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃(t : ℕ) (f : MachineState)
      (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute initializedProgram t s=some f ∧ Halted initializedProgram f ∧
      t ≤ 700*(s.indices 0+1)^3 ∧ Output s f pairs :=by
  obtain ⟨t,f,pairs,hr,ht,ho⟩:=initialized_runs s hpc hL
  exact ⟨t,f,pairs,stages_execute hr,stages_halted hr,ht,ho⟩

end NLARootSeedInitializedMachine
end
