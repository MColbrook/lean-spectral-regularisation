module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! The fixed raw consumer uses one linear conjugation buffer, one
matrix-vector buffer and one scalar product slot. Only the two raw
input tables are read; no vector norm or approximation oracle is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [
  .literal 116090 0,.literal 116091 1,.literal 116092 2,
  .add 116000 0 116090,.add 116001 1 116090,.add 116010 15 116090,
  .add 116011 16 116090,.add 116004 31 116090,
  .mul 116093 116001 116001,.mul 116094 116000 116092,.mul 116095 116001 116092,
  .add 116012 116004 116094,.add 116013 116012 116095,
  .add 116014 116013 116095,.add 116015 116014 116092,.literal 116016 0,
  .add 116030 18 116090,.add 116031 19 116090,.add 116032 20 116090,
  .add 116033 21 116090,.add 116034 22 116090,.add 116035 23 116090,
  .add 116036 24 116090,.add 116037 25 116090,.add 116038 26 116090,
  .add 116039 27 116090,.add 116040 28 116090,.add 116041 29 116090,
  .add 116042 30 116090,.add 116043 31 116090,.add 116044 32 116090,
  .add 116045 33 116090,.add 116046 34 116090,.add 116047 35 116090,
  .add 116048 4500 116090]

def conjugateAssignments : List Assignment := [
  .mul 116061 116001 116016,.mul 116061 116061 116092,.add 116061 116010 116061,
  .mul 116063 116093 116016,.mul 116063 116063 116092,.add 116063 116011 116063,
  .add 116060 116001 116090,.add 116062 116012 116090,.literal 116070 0,
  .mul 116064 116016 116092,.add 116064 116004 116064]

def productAssignments : List Assignment := [
  .add 47014 116001 116090,.add 47000 116001 116090,.literal 47001 1,
  .add 47002 116063 116090,.add 47003 116061 116090,.add 47004 116013 116090]

def pairingAssignments : List Assignment := [
  .literal 47014 1,.add 47000 116001 116090,.literal 47001 1,
  .add 47002 116012 116090,.add 47003 116013 116090,.add 47004 116014 116090]

def publishProgram : Program := [
  .literal 82 0 1,.read 80 116014 2,.write 116064 80 3,
  .indexAdd 116065 116064 116091 4,.write 116065 82 5,.halt]

def bodySources : List Program := [NLANaturalIndexCode.program conjugateAssignments,
  NLALocalIterationMixedMomentConjugateData.conjugateProgram,
  NLANaturalIndexCode.program productAssignments,NLAGeneralRectangularProductProgram.matrixProgram,
  NLANaturalIndexCode.program pairingAssignments,NLAGeneralRectangularProductProgram.matrixProgram,publishProgram]
def bodySize : ℕ := (bodySources.map List.length).sum
def bodyProgram : Program := chainCode bodySources 0 bodySize++[.halt]
def bodyBound (m : ℕ) : ℕ := 18*m*m+87*m+106

def loopProgram : Program := NLALocalIterationMixedMomentLoopCode.code 116016 116000 116091 bodyProgram

def returnAssignments : List Assignment := [
  .add 0 116000 116090,.add 1 116001 116090,.add 15 116004 116090,.add 31 116015 116090,
  .add 18 116030 116090,.add 19 116031 116090,.add 20 116032 116090,
  .add 21 116033 116090,.add 22 116034 116090,.add 23 116035 116090,
  .add 24 116036 116090,.add 25 116037 116090,.add 26 116038 116090,
  .add 27 116039 116090,.add 28 116040 116090,.add 29 116041 116090,
  .add 30 116042 116090,.add 32 116044 116090,.add 33 116045 116090,
  .add 34 116046 116090,.add 35 116047 116090,.add 4500 116048 116090]

def sources : List Program := [NLANaturalIndexCode.program initialAssignments,loopProgram,
  NLANaturalIndexCode.program returnAssignments]
def size : ℕ := (sources.map List.length).sum
def evaluatorProgram : Program := chainCode sources 0 size++[.halt]
def clock (n m : ℕ) : ℕ := n*(bodyBound m+2)+61

theorem assignment_lengths : initialAssignments.length=35 ∧ conjugateAssignments.length=11 ∧
    productAssignments.length=6 ∧ pairingAssignments.length=6 ∧ returnAssignments.length=22 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem body_halted (t : MachineState) (hp : t.pc=bodySize) : Halted bodyProgram t := by
  have h:=instruction_at_prefix (chainCode bodySources 0 bodySize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,bodySize] using h

theorem evaluator_halted (t : MachineState) (hp : t.pc=size) : Halted evaluatorProgram t := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,evaluatorProgram,hp,size] using h

theorem body_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution bodySources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=bodySize} :=
  NLARootChargedChainEndpoint.chain_executes bodySources bodySize
    (by change (NLANaturalIndexCode.program conjugateAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute evaluatorProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (NLANaturalIndexCode.program initialAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationMixedMomentProgram
end
