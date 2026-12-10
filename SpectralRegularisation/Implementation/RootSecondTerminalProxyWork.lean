module

public import SpectralRegularisation.Implementation.RootSecondTerminalDirectionsWork
public import SpectralRegularisation.Implementation.RootNaturalRegisterFrameWork
public import SpectralRegularisation.Implementation.RootRecurrentAdjustedPenaltyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootNaturalRegisterCompiler
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootRecurrentSelector
  NLARootInstalledArrayViews NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

set_option maxRecDepth 64000 in
set_option maxHeartbeats 15000000 in
theorem recurring_directions_preserve_proxy : 118000∉naturalWrites recurringDirections := by decide +kernel

theorem proxy_after_directions {p : Parameters} {s f : MachineState} {i : Fin p.n} {ticks : ℕ}
    (h : Directions p.n s f i) (span : s.indices 118000+2*(p.n*p.n)≤s.indices 31)
    (ex : execute recurringDirections ticks {s with pc:=0}=some f) :
    f.indices 118000+2*(p.n*p.n)≤f.indices 31 ∧ physicalE p.n f=physicalE p.n s := by
  have ptr : f.indices 118000=s.indices 118000:=
    execute_index_frame recurringDirections ticks {s with pc:=0} f _ recurring_directions_preserve_proxy ex
  refine ⟨ptr ▸ span.trans h.grows,?_⟩
  unfold physicalE
  rw [ptr,←matrix_words,←matrix_words]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ span h.original
end NLARootTerminalContinuation
end
