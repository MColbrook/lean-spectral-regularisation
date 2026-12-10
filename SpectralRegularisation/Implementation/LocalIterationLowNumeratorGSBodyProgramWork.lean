module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveUpdateExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologExecutionWork

@[expose] public section

/-! Fixed original-column GS body. The actual residual squared sum selects
the positive normalization/update branch; the zero branch leaves the basis
unchanged. Coefficients are always written in original column order. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSBodyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def zeroProgram : Program := [.literal 82 0 1,.halt]
def skipProgram : Program := [.halt]
def choiceProgram : Program := NLALocalIterationLowNumeratorRealChoice.code 82 64
  NLALocalIterationLowNumeratorPositiveUpdateProgram.positiveUpdateProgram skipProgram
def choiceSize : ℕ := NLALocalIterationLowNumeratorRealChoice.size
  NLALocalIterationLowNumeratorPositiveUpdateProgram.positiveUpdateProgram skipProgram
def sources : List Program := [NLALocalIterationLowNumeratorPrologProgram.prologProgram,zeroProgram,choiceProgram,
  program NLALocalIterationLowNumeratorCopyBackArguments.coefficientAssignments,
  NLALocalIterationLowNumeratorConjugateCopyProgram.conjugateCopyProgram]
def size : ℕ := (sources.map List.length).sum
def bodyProgram : Program := chainCode sources 0 size++[.halt]
def clock (d r : ℕ) : ℕ := 500*(d+1)*(r+1)
def loopProgram : Program := NLALocalIterationMixedMomentLoopCode.code 119016 119001 119094 bodyProgram

theorem body_halted (s : MachineState) (hp : s.pc=size) : Halted bodyProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (NLALocalIterationLowNumeratorPrologProgram.prologProgram :: _)≠[];intro h;cases h)
    initial final ticks hp he

end NLALocalIterationLowNumeratorGSBodyProgram
end
