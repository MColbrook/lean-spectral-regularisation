module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCopyBackCallsWork

@[expose] public section

/-! Positive residual branch including the actual early basis-row update.
The original row ordering is unchanged and the temporary is explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPositiveUpdateProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def sources : List Program := [NLALocalIterationLowNumeratorPositiveProgram.positiveProgram,
  program NLALocalIterationLowNumeratorCopyBackArguments.normalizedAssignments,
  NLALocalIterationLowNumeratorConjugateCopyProgram.conjugateCopyProgram]
def size : ℕ := (sources.map List.length).sum
def positiveUpdateProgram : Program := chainCode sources 0 size++[.halt]
def clock (d : ℕ) : ℕ := 138*d+177

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted positiveUpdateProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,positiveUpdateProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute positiveUpdateProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (NLALocalIterationLowNumeratorPositiveProgram.positiveProgram :: _)≠[];intro h;cases h)
    initial final ticks hp he

end NLALocalIterationLowNumeratorPositiveUpdateProgram
end
