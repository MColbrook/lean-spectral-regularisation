module

public import SpectralRegularisation.Implementation.RootSeedReductionStagesWork
public import SpectralRegularisation.Implementation.RootSeedReductionMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem reductionProgram_correct (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃(t : ℕ) (f : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute reductionProgram t s=some f ∧ Halted reductionProgram f ∧
      t ≤ reductionClock (s.indices 0) (s.indices 18) ∧ Output s f pairs :=by
  obtain ⟨tOuter,tClip,o,k,pairs,hr,ht,ho,hc⟩:=actual_stages s hpc hL
  exact ⟨10+1+tOuter+1+6+1+tClip+1+9+1,finalState s k,pairs,
    stages_execute hr,stages_halted hr,ht,chain_output hL ho hc⟩

end NLARootSeedReductionMachine
end
