module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsScalarWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual one-transpose, per-label squared-sum/pairing program.
Generic relocation and chain proofs are attributed ordinary compiler reuse.
The private Nat bank is113600..113699; REAL>=67 is preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [
  .literal 113690 0,.literal 113691 1,.literal 113692 2,
  .add 113600 0 113690,.add 113601 1 113690,
  .add 113610 15 113690,.add 113611 16 113690,.add 113604 31 113690,
  .mul 113693 113600 113600,.mul 113694 113600 113692,
  .add 113612 113604 113694,.mul 113695 113693 113692,
  .add 113613 113612 113695,.add 113614 113613 113694,
  .add 113615 113614 113694,.add 113617 113615 113694,
  .literal 113616 0,
  .add 113630 18 113690,.add 113631 19 113690,.add 113632 20 113690,
  .add 113633 21 113690,.add 113634 22 113690,.add 113635 23 113690,
  .add 113636 24 113690,.add 113637 25 113690,.add 113638 26 113690,
  .add 113639 27 113690,.add 113640 28 113690,.add 113641 29 113690,
  .add 113642 30 113690,.add 113643 31 113690,.add 113644 32 113690,
  .add 113645 33 113690,.add 113646 34 113690,.add 113647 35 113690,
  .add 113648 4500 113690,
  .add 3200 113600 113690,.add 3201 113600 113690,
  .add 3202 113610 113690,.add 3203 113612 113690]

def alphaAssignments : List Assignment := [
  .mul 113662 113600 113616,.mul 113662 113662 113692,
  .add 113662 113612 113662,.mul 113660 113616 113692,
  .add 113660 113613 113660,.add 59000 113600 113690,
  .add 59001 113662 113690,.add 59002 113691 113690]

def betaAssignments : List Assignment := [
  .mul 113663 113600 113616,.mul 113663 113663 113692,
  .add 113663 113611 113663,.mul 113660 113616 113692,
  .add 113660 113614 113660,.add 59000 113600 113690,
  .add 59001 113663 113690,.add 59002 113691 113690]

def pairAssignments : List Assignment := [
  .mul 113664 113616 113692,.add 113664 113615 113664,
  .literal 47014 1,.add 47000 113600 113690,.literal 47001 1,
  .add 47002 113663 113690,.add 47003 113662 113690,
  .add 47004 113664 113690]

def bodySources : List Program := [program alphaAssignments,
  NLAVectorSquaredSumProgram.squaredSumProgram,
  NLALocalIterationCandidateStatisticsScalar.storeProgram,program betaAssignments,
  NLAVectorSquaredSumProgram.squaredSumProgram,
  NLALocalIterationCandidateStatisticsScalar.storeProgram,program pairAssignments,
  NLAGeneralRectangularProductProgram.matrixProgram]

def bodySize : ℕ := (bodySources.map List.length).sum

def bodyProgram : Program := chainCode bodySources 0 bodySize++[.halt]

def bodyClock (n : ℕ) : ℕ := 2*(7+10*n)+2*4+
  NLAGeneralRectangularProductProgram.clock 1 1 n+24+8

def advanceAssignments : List Assignment := [.add 113616 113616 113691]

def returnAssignments : List Assignment := [
  .add 0 113600 113690,.add 1 113601 113690,
  .add 15 113613 113690,.add 16 113614 113690,
  .add 17 113615 113690,.add 31 113617 113690,
  .add 18 113630 113690,.add 19 113631 113690,.add 20 113632 113690,
  .add 21 113633 113690,.add 22 113634 113690,.add 23 113635 113690,
  .add 24 113636 113690,.add 25 113637 113690,.add 26 113638 113690,
  .add 27 113639 113690,.add 28 113640 113690,.add 29 113641 113690,
  .add 30 113642 113690,.add 32 113644 113690,.add 33 113645 113690,
  .add 34 113646 113690,.add 35 113647 113690,.add 4500 113648 113690]

def kernelBlockLengths (transpose body : Program) : List ℕ :=
  [(program initialAssignments).length,transpose.length,1,body.length,
    (program advanceAssignments).length,(program returnAssignments).length,1]

def kernelAddress (transpose body : Program) (b : ℕ) : ℕ :=
  ((kernelBlockLengths transpose body).take b).sum

def kernelCall (transpose body : Program) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress transpose body b)
    (.copy 0 0 (kernelAddress transpose body next)))

def kernelBlock (transpose body : Program) : ℕ → Program
  | 0 => kernelCall transpose body 0 1 (program initialAssignments)
  | 1 => kernelCall transpose body 1 2 transpose
  | 2 => [.indexBranchLT 113616 113600 (kernelAddress transpose body 3) (kernelAddress transpose body 5)]
  | 3 => kernelCall transpose body 3 4 body
  | 4 => kernelCall transpose body 4 2 (program advanceAssignments)
  | 5 => kernelCall transpose body 5 6 (program returnAssignments)
  | _ => [.halt]

def kernelBefore (transpose body : Program) (b : ℕ) : Program :=
  ((List.range 7).take b).flatMap (kernelBlock transpose body)

def kernelAfter (transpose body : Program) (b : ℕ) : Program :=
  ((List.range 7).drop (b+1)).flatMap (kernelBlock transpose body)

def blockLengths : List ℕ := kernelBlockLengths
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram

def address (b : ℕ) : ℕ := kernelAddress
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b

def call (b next : ℕ) (kernel : Program) : Program := kernelCall
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b next kernel

def block (b : ℕ) : Program := kernelBlock
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b

def statisticsProgram : Program := (List.range 7).flatMap block

def beforeBlocks (b : ℕ) : Program := kernelBefore
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b

def afterBlocks (b : ℕ) : Program := kernelAfter
  NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b

def callResult (_b next : ℕ) (t : MachineState) : MachineState := {t with pc:=address next}

def prepared (b next : ℕ) (args : List Assignment) (t : MachineState) : MachineState :=
  callResult b next (run args {t with pc:=0})

def guarded (t : MachineState) : MachineState :=
  {t with pc:=if t.indices 113616<t.indices 113600 then address 3 else address 5}

def clock (n : ℕ) : ℕ := NLAOrdinaryRectangularTransposeProgram.transposeClock n n+
  n*(bodyClock n+4)+68

theorem metadata_lengths : initialAssignments.length=40 ∧ alphaAssignments.length=8 ∧
    betaAssignments.length=8 ∧ pairAssignments.length=8 ∧ advanceAssignments.length=1 ∧
    returnAssignments.length=24 ∧ bodySources.length=8 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem body_halted (t : MachineState) (hp : t.pc=bodySize) : Halted bodyProgram t := by
  have h:=instruction_at_prefix (chainCode bodySources 0 bodySize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,bodyProgram,hp,bodySize] using h

theorem body_chain_executes (initial final : MachineState) (ticks : ℕ) (hp : initial.pc=0)
    (h : ChainExecution bodySources initial ticks final) :
    execute bodyProgram ticks initial=some {final with pc:=bodySize} :=
  NLARootChargedChainEndpoint.chain_executes bodySources bodySize
    (by change (program alphaAssignments :: _)≠[];intro h;cases h) initial final ticks hp h

end NLALocalIterationCandidateStatisticsProgram
end
