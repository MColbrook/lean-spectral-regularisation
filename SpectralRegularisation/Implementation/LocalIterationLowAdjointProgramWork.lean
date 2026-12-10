module

public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Genuinely rectangular linear adjoint: for each input column, gather
one complex entry per source row with stride=cols into a contiguous buffer,
then conjugate into one complete output row. No square padding is used.
Existing copy26 and conjugation kernels retain their original credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [
  .literal 119090 0,.literal 119091 1,.literal 119092 2,.literal 119055 0]

def gatherAssignments : List Assignment := [
  .mul 119066 119055 119092,.add 119056 119052 119066,
  .mul 119067 119055 119050,.mul 119068 119067 119092,.add 119057 119054 119068,
  .add 0 119050 119090,.literal 1 1,.add 2 119051 119090,.literal 3 1,
  .add 15 119056 119090,.add 16 119053 119090]

def conjugateAssignments : List Assignment := [
  .add 116060 119050 119090,.add 116061 119053 119090,.add 116062 119057 119090,
  .literal 116070 0,.literal 116090 0,.literal 116091 1,.literal 116092 2]

def bodySources : List Program := [program gatherAssignments,
  NLAStridedRowCopyProgram.rowCopyProgram,program conjugateAssignments,
  NLALocalIterationMixedMomentConjugateData.conjugateProgram]
def bodySize : ℕ := (bodySources.map List.length).sum
def bodyProgram : Program := chainCode bodySources 0 bodySize++[.halt]
def bodyBound (rows : ℕ) : ℕ := 65*rows+50
def loopProgram : Program := NLALocalIterationMixedMomentLoopCode.code 119055 119051 119091 bodyProgram
def sources : List Program := [program initialAssignments,loopProgram]
def size : ℕ := (sources.map List.length).sum
def adjointProgram : Program := chainCode sources 0 size++[.halt]
def clock (rows cols : ℕ) : ℕ := cols*(bodyBound rows+2)+7

theorem assignment_lengths : initialAssignments.length=4 ∧ gatherAssignments.length=11 ∧
    conjugateAssignments.length=7 := ⟨rfl,rfl,rfl⟩

theorem body_halted (s : MachineState) (hp : s.pc=bodySize) : Halted bodyProgram s := by
  have h:=instruction_at_prefix (chainCode bodySources 0 bodySize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,bodySize] using h

theorem adjoint_halted (s : MachineState) (hp : s.pc=size) : Halted adjointProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,adjointProgram,hp,size] using h

theorem body_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution bodySources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=bodySize} :=
  NLARootChargedChainEndpoint.chain_executes bodySources bodySize
    (by change (program gatherAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute adjointProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program initialAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowAdjointProgram
end
