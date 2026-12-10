module

public import SpectralRegularisation.Implementation.RootSeedCoefficientRootProducerWork
public import SpectralRegularisation.Implementation.RootSeedRealPrecisionExecutionWork
public import SpectralRegularisation.Implementation.RootSeedExactJitterExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One fixed program computes the dyadic precision from the real input,
the characteristic-polynomial root approximation, and the exact positive
jitter. All three charged executions will be constructed by its endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRootJitterProgram
open Polynomial DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedKrylovWordBridge

def sources : List Program := [NLARootSeedRealPrecisionProgram.precisionProgram,
  NLARootSeedNormalizedRootProgram.seedRootProgram,NLARootSeedExactJitter.jitterProgram]

def size : ℕ := (sources.map List.length).sum
def rootJitterProgram : Program := chainCode sources 0 size ++ [.halt]

def sourcePolynomial (initial : MachineState) : ℂ[X] :=
  (matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly

def precisionBits (initial : MachineState) : ℕ :=
  NLARootSeedActualRootBounds.seedBits (initial.indices 0)
    (NLARootSeedRealPrecisionExecution.countLevel initial)

def jitterExponent (initial : MachineState) : ℕ :=
  64*(initial.indices 0)^2*(NLARootSeedRealPrecisionExecution.countLevel initial+1)

def rootBudget (initial : MachineState) : ℝ :=
  (NLARootCirclePreparationExecution.preparationClock 2 (initial.indices 0):ℝ)+
    NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight (initial.indices 0)*
      (NLARootRecursionLogSize.inputLog (initial.indices 0) (precisionBits initial)
        (NLARootCirclePreparationProgram.workspaceEnd 2 (initial.indices 0) (initial.indices 31)):ℝ)^12+
    11*(initial.indices 0:ℝ)+77

def timeBudget (initial : MachineState) : ℝ := rootBudget initial+
  ((3*NLARootSeedRealPrecisionExecution.countLevel initial+23+
    (13*Nat.clog 2 (jitterExponent initial+1)+21)+3:ℕ):ℝ)

theorem compiled_length : (chainCode sources 0 size).length=size :=
  chainCode_length sources 0 size

theorem root_jitter_halted (s : MachineState) (hp : s.pc=size) : Halted rootJitterProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [compiled_length] at h
  simpa only [Halted,rootJitterProgram,hp] using h

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (ht : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute rootJitterProgram ticks initial=some {final with pc:=size} := by
  have hne : sources ≠ [] := by intro h; cases h
  exact NLARootChargedChainEndpoint.chain_executes sources size hne initial final ticks hp ht

end NLARootSeedRootJitterProgram
end
