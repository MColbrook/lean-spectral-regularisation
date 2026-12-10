module

public import SpectralRegularisation.Implementation.RootRequestFloorWork
public import SpectralRegularisation.Implementation.RootStableOutputWork
public import SpectralRegularisation.Implementation.RootStableBaseWork
public import SpectralRegularisation.Implementation.RootRecoveryEntryWork
public import SpectralRegularisation.Implementation.RootDerivativePreparationProgramWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnOuterWork
public import SpectralRegularisation.Implementation.RootQueryRecoveryHandoffWork
public import SpectralRegularisation.Implementation.BalancedRecoveryReservedOutputWork
public import SpectralRegularisation.Implementation.RootFactorNormalizationProgramWork
public import SpectralRegularisation.Implementation.RootFactorChildSetupWork
public import SpectralRegularisation.Implementation.RootFactorReturnExecutionWork
public import SpectralRegularisation.Implementation.RootRescaledCopyWork
public import SpectralRegularisation.Implementation.RootFactorMergeStableClientsWork

@[expose] public section

/-! One finite recursive root controller, independent of runtime degree,
precision, polynomial and addresses. Calls re-enter label0; return phases are
ordinary natural data0/1/2/3, decoded by three fixed comparisons. There is no
recursive-call opcode, indirect jump, floor, logarithm or root oracle.
This file establishes the literal code/labels and halt location, not its
whole recursive execution or asymptotic bound. All kernel execution, recursive
induction and mathematical-domain obligations remain explicit downstream.

The output arena is reserved before query workspace. Both factor children use
one child arena. The first circle child's roots are physically copied/rescaled
to the parent output before the sibling reuses that arena. The cluster branch
skips that first recursive call and uses the actual constant-fill final merge.
Attribution: all imported kernel code and the fragment compiler are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveCoreProgram
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

def literalBranchFragment (reg bound yes no : ℕ) : Fragment where
  size:=2
  code:=fun labels start=>[
    .indexLiteral 33524 bound (start+1),
    .indexBranchLT reg 33524 (labels yes) (labels no)]
  code_length:=by intros;rfl

def largeReturnSources (radix : ℕ) : List Program := [
  NLARootDerivativeReturnOuter.returnOuterProgram radix,
  NLARootQueryRecoveryHandoff.handoffProgram radix]

def firstCopySources : List Program := [
  NLARootFactorChildSetup.firstCopyProgram,NLARootRescaledCopy.rescaleProgram,
  NLARootFactorChildSetup.saveFirstProgram,NLARootFactorFrameWords.storePairProgram 10 33201 33202]

def parts (radix power : ℕ) : List Fragment := [
  kernelFragment NLARootRequestFloor.floorProgram 1,
  literalBranchFragment 0 2 2 3,
  kernelFragment NLARootBaseExecution.baseProgram 20,
  kernelFragment NLARootStableOutput.reserveProgram 4,
  literalBranchFragment 0 201 5 6,
  kernelFragment (NLARootRecoveryEntry.smallProgram radix) 8,
  kernelFragment NLARootDerivativePreparationProgram.preparationProgram 0,
  chainFragment (largeReturnSources radix) 8,
  kernelFragment (NLABalancedRecoveryReservedOutput.recoveryProgram radix power) 9,
  kernelFragment (NLARootFactorNormalization.normalizationProgram radix) 10,
  literalBranchFragment 32011 2 11 14,
  kernelFragment NLARootFactorChildSetup.innerCallProgram 0,
  kernelFragment NLARootFactorReturn.returnProgram 13,
  chainFragment firstCopySources 14,
  kernelFragment NLARootFactorChildSetup.outerCallProgram 0,
  kernelFragment NLARootFactorReturn.returnProgram 16,
  kernelFragment NLARootStableOutput.outputProgram 17,
  literalBranchFragment 32011 2 18 19,
  kernelFragment NLARootFactorMerge.stableCircleMergeProgram 20,
  kernelFragment NLARootFactorMerge.stableClusterMergeProgram 20,
  literalBranchFragment 33000 1 23 21,
  literalBranchFragment 33000 2 7 22,
  literalBranchFragment 33000 3 12 15,
  branchFragment (fun _=>.halt)]

def coreProgram (radix power : ℕ) : Program := assemble (parts radix power)

def label (radix power stage : ℕ) : ℕ := fragmentOffset (parts radix power) stage

def fixedProgram : Program := coreProgram 4 2

theorem parts_length (radix power : ℕ) : (parts radix power).length=24 := rfl

theorem entry_label (radix power : ℕ) : label radix power 0=0 := rfl

theorem program_length (radix power : ℕ) :
    (coreProgram radix power).length=((parts radix power).map Fragment.size).sum := by
  exact assembleAt_length _ _ _

theorem core_halted (radix power : ℕ) (s : MachineState) (hpc : s.pc=label radix power 23) :
    Halted (coreProgram radix power) s := by
  have h:=assembled_branch_fetch (parts radix power) 23 (by rw [parts_length];decide)
    (fun _=>.halt) (by rfl)
  simpa only [Halted,coreProgram,hpc,label] using h

theorem firstCopy_source_size : (firstCopySources.map List.length).sum=66 := by
  simp [firstCopySources,NLARootFactorChildSetup.program_lengths,
    NLARootRescaledCopy.rescale_length,NLARootFactorFrameWords.storePair_length]

end NLARootRecursiveCoreProgram
end
