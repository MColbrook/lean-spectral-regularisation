module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRealChoiceWork
public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual active-rank scan. It reads each produced real flag, copies
exactly the positive basis/H rows in original order, publishes its actual
flag and increments actual q. No rank or active-index array is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def adjointAssignments : List Assignment := [
  .add 119050 119001 119093,.add 119051 119001 119093,.add 119052 119021 119093,
  .add 119053 119033 119093,.add 119054 119034 119093]
def initialAssignments : List Assignment := [.literal 119140 0,.literal 119018 0]
def setupProgram : Program := [.indexAdd 119147 119022 119140 1,.read 64 119147 2,.literal 82 0 3,.halt]
def basisAssignments : List Assignment := [
  .mul 119141 119140 119000,.mul 119142 119141 119095,.add 119143 119020 119142,
  .mul 119144 119018 119000,.mul 119145 119144 119095,.add 119146 119035 119145,
  .add 0 119000 119093,.add 15 119143 119093,.add 16 119146 119093]
def coefficientAssignments : List Assignment := [
  .mul 119141 119140 119001,.mul 119142 119141 119095,.add 119143 119034 119142,
  .mul 119144 119018 119001,.mul 119145 119144 119095,.add 119146 119036 119145,
  .add 0 119001 119093,.add 15 119143 119093,.add 16 119146 119093]
def publishProgram : Program := [.indexAdd 119148 119037 119018 1,.write 119148 64 2,
  .indexAdd 119018 119018 119094 3,.halt]
def positiveSources : List Program := [program basisAssignments,NLAComplexArrayCopy.copyProgram,
  program coefficientAssignments,NLAComplexArrayCopy.copyProgram,publishProgram]
def positiveSize : ℕ := (positiveSources.map List.length).sum
def positiveProgram : Program := chainCode positiveSources 0 positiveSize++[.halt]
def positiveClock (d r : ℕ) : ℕ := 12*d+12*r+58
def skipProgram : Program := [.halt]
def choiceProgram : Program := NLALocalIterationLowNumeratorRealChoice.code 82 64 positiveProgram skipProgram
def bodySources : List Program := [setupProgram,choiceProgram]
def bodySize : ℕ := (bodySources.map List.length).sum
def bodyProgram : Program := chainCode bodySources 0 bodySize++[.halt]
def bodyClock (d r : ℕ) : ℕ := 50*(d+r+2)
def loopProgram : Program := NLALocalIterationMixedMomentLoopCode.code 119140 119001 119094 bodyProgram

theorem assignment_lengths : adjointAssignments.length=5 ∧ initialAssignments.length=2 ∧
    basisAssignments.length=9 ∧ coefficientAssignments.length=9 := ⟨rfl,rfl,rfl,rfl⟩

theorem positive_halted (s : MachineState) (hp : s.pc=positiveSize) : Halted positiveProgram s := by
  have h:=instruction_at_prefix (chainCode positiveSources 0 positiveSize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,positiveProgram,hp,positiveSize] using h

theorem positive_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution positiveSources initial ticks final) :
    execute positiveProgram ticks initial=some {final with pc:=positiveSize} :=
  NLARootChargedChainEndpoint.chain_executes positiveSources positiveSize
    (by change (program basisAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

theorem body_halted (s : MachineState) (hp : s.pc=bodySize) : Halted bodyProgram s := by
  have h:=instruction_at_prefix (chainCode bodySources 0 bodySize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,bodySize] using h

theorem body_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution bodySources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=bodySize} :=
  NLARootChargedChainEndpoint.chain_executes bodySources bodySize
    (by change (setupProgram :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowNumeratorCompactionProgram
end
