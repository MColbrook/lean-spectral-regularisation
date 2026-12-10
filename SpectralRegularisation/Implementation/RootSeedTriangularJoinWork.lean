module

public import SpectralRegularisation.Implementation.RootSeedTriangularProgramWork

@[expose] public section

/-! Joining already constructed actual chain executions charges every
compiled transfer once. The final endpoint constructs each constituent. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularJoin
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem chain_append {sources : List Program} {initial middle : MachineState} {ticks : ℕ}
    (h : ChainExecution sources initial ticks middle)
    (rest : List Program) (final : MachineState) (tailTicks : ℕ)
    (k : ChainExecution rest middle tailTicks final) :
    ChainExecution (sources++rest) initial (ticks+tailTicks) final := by
  induction h with
  | nil s => simpa using k
  | @cons source sources input next output firstTicks remaining first halted tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using
      (ChainExecution.cons source (sources++rest) input next final firstTicks (remaining+tailTicks)
        first halted (ih k))

end NLARootSeedTriangularJoin
end
