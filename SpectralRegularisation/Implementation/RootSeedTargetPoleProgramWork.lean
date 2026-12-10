module

public import SpectralRegularisation.Implementation.RootSeedRootJitterExecutionWork
public import SpectralRegularisation.Implementation.RootSeedTargetProductDataWork
public import SpectralRegularisation.Implementation.ComplexSortShiftAllocatedGeometryWork

@[expose] public section

/-! Fixed actual root/jitter, allocated complex sorting and target-product
pipeline. Its endpoint constructs all three executions internally. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetPoleProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def sources : List Program := [NLARootSeedRootJitterProgram.rootJitterProgram,
  NLAComplexSortShiftAllocatedProgram.allocatedProgram,NLARootSeedTargetProductProgram.targetProgram]

def size : ℕ := (sources.map List.length).sum
def targetPoleProgram : Program := chainCode sources 0 size ++ [.halt]

def timeBudget (initial : MachineState) : ℝ := NLARootSeedRootJitterProgram.timeBudget initial+
  ((8*(initial.indices 0)^2+44*initial.indices 0+41+
    (NLAPolynomialProductTreeRootExecution.treeClock 2 (initial.indices 0)+56)+3:ℕ):ℝ)

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem target_pole_halted (s : MachineState) (hp : s.pc=size) : Halted targetPoleProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,targetPoleProgram,hp] using h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (ht : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute targetPoleProgram ticks initial=some {final with pc:=size} := by
  have hne : sources ≠ [] := by intro h; cases h
  exact NLARootChargedChainEndpoint.chain_executes sources size hne initial final ticks hp ht

end NLARootSeedTargetPoleProgram
end
