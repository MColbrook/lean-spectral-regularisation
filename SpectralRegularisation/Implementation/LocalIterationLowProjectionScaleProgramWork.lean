module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRealChoiceWork
public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Guarded in-place projection division. Each real squared-norm flag is
read. Positive flags use the checked one-complex-word scalar division;
zero flags write two literal zeros and execute no division. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [
  .literal 119090 0,.literal 119091 1,.literal 119092 2,.literal 119073 0]

def setupProgram : Program := [
  .indexAdd 119074 119071 119073 1,
  .indexMul 119077 119073 119092 2,
  .indexAdd 119075 119072 119077 3,
  .indexAdd 119076 119075 119091 4,
  .read 80 119074 5,.literal 82 0 6,.copy 8 80 7,.literal 9 0 8,
  .indexLiteral 16 1 9,.indexAdd 15 119075 119090 10,.halt]

def zeroProgram : Program := [.write 119075 82 1,.write 119076 82 2,.halt]

def choiceProgram : Program := NLALocalIterationLowNumeratorRealChoice.code 82 80
  NLAComplexPolynomialScale.scaleProgram zeroProgram

def bodySources : List Program := [setupProgram,choiceProgram]
def bodySize : ℕ := (bodySources.map List.length).sum
def bodyProgram : Program := chainCode bodySources 0 bodySize++[.halt]
def loopProgram : Program := NLALocalIterationMixedMomentLoopCode.code 119073 119070 119091 bodyProgram
def sources : List Program := [program initialAssignments,loopProgram]
def size : ℕ := (sources.map List.length).sum
def scaleProgram : Program := chainCode sources 0 size++[.halt]
def clock (count : ℕ) : ℕ := 42*count+7

theorem lengths : initialAssignments.length=4 ∧ setupProgram.length=11 ∧ zeroProgram.length=3 :=
  ⟨rfl,rfl,rfl⟩

theorem body_halted (s : MachineState) (hp : s.pc=bodySize) : Halted bodyProgram s := by
  have h:=instruction_at_prefix (chainCode bodySources 0 bodySize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,bodySize] using h

theorem scale_halted (s : MachineState) (hp : s.pc=size) : Halted scaleProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,scaleProgram,hp,size] using h

theorem body_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution bodySources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=bodySize} :=
  NLARootChargedChainEndpoint.chain_executes bodySources bodySize
    (by change (setupProgram :: _)≠[];intro h;cases h) initial final ticks hp he

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute scaleProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program initialAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowProjectionScaleProgram
end
