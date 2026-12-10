module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorInitializationExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorLayoutGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleExecutionWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork
public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork

@[expose] public section

/-! The actual projection/residual part of one original low-row column.
The rectangular gathers and adjoint are linear in their genuine shape.
No rank, scalar norm or successful trace is supplied to this program. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def gatherAssignments : List Assignment := [
  .mul 119042 119016 119095,.add 119043 119010 119042,
  .add 0 119000 119093,.literal 1 1,.add 2 119001 119093,.literal 3 1,
  .add 15 119043 119093,.add 16 119023 119093]

def dotAssignments : List Assignment := [
  .add 47014 119001 119093,.add 47000 119000 119093,.literal 47001 1,
  .add 47002 119020 119093,.add 47003 119023 119093,.add 47004 119024 119093]

def scaleAssignments : List Assignment := [
  .add 119070 119001 119093,.add 119071 119022 119093,.add 119072 119024 119093]

def adjointAssignments : List Assignment := [
  .add 119050 119001 119093,.add 119051 119000 119093,.add 119052 119020 119093,
  .add 119053 119025 119093,.add 119054 119026 119093]

def sumAssignments : List Assignment := [
  .add 47014 119000 119093,.add 47000 119001 119093,.literal 47001 1,
  .add 47002 119026 119093,.add 47003 119024 119093,.add 47004 119027 119093]

def subtractAssignments : List Assignment := [
  .add 0 119006 119093,.add 15 119023 119093,.add 16 119027 119093,.add 17 119028 119093]

def squareAssignments : List Assignment := [
  .add 59000 119000 119093,.add 59001 119028 119093,.literal 59002 1]

def gatherSources : List Program := [program gatherAssignments,NLAStridedRowCopyProgram.rowCopyProgram]
def gatherSize : ℕ := (gatherSources.map List.length).sum
def gatherProgram : Program := chainCode gatherSources 0 gatherSize++[.halt]
def gatherClock (d : ℕ) : ℕ := 28*d+35

def sources : List Program := [
  program gatherAssignments,NLAStridedRowCopyProgram.rowCopyProgram,
  program dotAssignments,NLAGeneralRectangularProductProgram.matrixProgram,
  program scaleAssignments,NLALocalIterationLowProjectionScaleProgram.scaleProgram,
  program adjointAssignments,NLALocalIterationLowAdjointProgram.adjointProgram,
  program sumAssignments,NLAGeneralRectangularProductProgram.matrixProgram,
  program subtractAssignments,NLARealWordSubtract.subtractProgram,
  program squareAssignments,NLAVectorSquaredSumProgram.squaredSumProgram]

def size : ℕ := (sources.map List.length).sum
def prologProgram : Program := chainCode sources 0 size++[.halt]
def clock (d r : ℕ) : ℕ := 101*(d*r)+140*d+74*r+140

theorem assignment_lengths : gatherAssignments.length=8 ∧ dotAssignments.length=6 ∧
    scaleAssignments.length=3 ∧ adjointAssignments.length=5 ∧ sumAssignments.length=6 ∧
    subtractAssignments.length=4 ∧ squareAssignments.length=3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gather_halted (s : MachineState) (hp : s.pc=gatherSize) : Halted gatherProgram s := by
  have h:=instruction_at_prefix (chainCode gatherSources 0 gatherSize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,gatherProgram,hp,gatherSize] using h

theorem gather_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution gatherSources initial ticks final) :
    execute gatherProgram ticks initial=some {final with pc:=gatherSize} :=
  NLARootChargedChainEndpoint.chain_executes gatherSources gatherSize
    (by change (program gatherAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

theorem prolog_halted (s : MachineState) (hp : s.pc=size) : Halted prologProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,prologProgram,hp,size] using h

theorem chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (he : ChainExecution sources initial ticks final) :
    execute prologProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size
    (by change (program gatherAssignments :: _)≠[];intro h;cases h) initial final ticks hp he

end NLALocalIterationLowNumeratorPrologProgram
end
