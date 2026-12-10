module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorNormalizeStoreWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorTraceAppendWork

@[expose] public section

/-! Fixed positive-residual branch through actual normalization,
recomputed squared flag and diagonal coefficient publication. The
original source and all real normalization factors are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPositiveProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def sources : List Program := [program NLALocalIterationLowNumeratorNormalizeProgram.normalizeAssignments,
  NLAVectorNormalizationProgram.normalizationProgram,
  program NLALocalIterationLowNumeratorNormalizeProgram.squareAssignments,
  NLAVectorSquaredSumProgram.squaredSumProgram,NLALocalIterationLowNumeratorNormalizeProgram.storeProgram]
def size : ℕ := (sources.map List.length).sum
def positiveProgram : Program := chainCode sources 0 size++[.halt]
def clock (d : ℕ) : ℕ := 89*d+134

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted positiveProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,positiveProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute positiveProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program NLALocalIterationLowNumeratorNormalizeProgram.normalizeAssignments :: _)≠[];intro h;cases h)
    initial final ticks hp he

end NLALocalIterationLowNumeratorPositiveProgram
end
