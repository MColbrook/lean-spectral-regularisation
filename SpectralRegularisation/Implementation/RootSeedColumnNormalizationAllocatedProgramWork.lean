module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationProgramWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! A single fixed allocated column-normalization program. Four ordinary
transposes provide the original X transpose, a copied Y and the final X;
the fourth buffer is reused as the temporary Y transpose before the loop.
All pointers come from ordinary literal/add/mul assignments. The program
preserves the original seed outputs and publishes new X/Y/factors/frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 104090 0,.literal 104091 1,.literal 104092 2,
  .add 104000 0 104090,
  .add 104015 15 104090,.add 104016 16 104090,.add 104017 17 104090,
  .add 104018 18 104090,.add 104019 19 104090,.add 104020 20 104090,
  .add 104021 21 104090,.add 104022 22 104090,.add 104023 23 104090,
  .add 104024 24 104090,.add 104025 25 104090,.add 104026 26 104090,
  .add 104027 27 104090,.add 104028 28 104090,.add 104029 29 104090,
  .add 104030 30 104090,.add 104031 31 104090,.add 104032 32 104090,
  .add 104033 33 104090,.add 104034 34 104090,.add 104035 35 104090,
  .add 104045 4500 104090,
  .mul 104107 104000 104000,.mul 104108 104107 104092,
  .add 104161 104031 104090,.add 104162 104161 104108,
  .add 104163 104162 104108,.add 104164 104163 104108,
  .add 104165 104164 104108,.mul 104109 104000 104092,
  .add 104166 104165 104109,
  .add 3200 104000 104090,.add 3201 104000 104090,
  .add 3202 91084 104090,.add 3203 104161 104090]

def yTransposeAssignments : List Assignment := [
  .add 3200 104000 104090,.add 3201 104000 104090,
  .add 3202 91085 104090,.add 3203 104164 104090]

def yCopyAssignments : List Assignment := [
  .add 3200 104000 104090,.add 3201 104000 104090,
  .add 3202 104164 104090,.add 3203 104163 104090]

def rowsAssignments : List Assignment := [
  .add 103020 104000 104090,.add 103021 104161 104090,
  .add 103022 104162 104090,.add 103023 104163 104090,
  .add 103024 104165 104090]

def xTransposeAssignments : List Assignment := [
  .add 3200 104000 104090,.add 3201 104000 104090,
  .add 3202 104162 104090,.add 3203 104164 104090]

def restoreAssignments : List Assignment := [
  .add 0 104000 104090,
  .add 15 104015 104090,.add 16 104016 104090,.add 17 104017 104090,
  .add 18 104018 104090,.add 19 104019 104090,.add 20 104020 104090,
  .add 21 104021 104090,.add 22 104022 104090,.add 23 104023 104090,
  .add 24 104024 104090,.add 25 104025 104090,.add 26 104026 104090,
  .add 27 104027 104090,.add 28 104028 104090,.add 29 104029 104090,
  .add 30 104030 104090,.add 32 104032 104090,.add 33 104033 104090,
  .add 34 104034 104090,.add 35 104035 104090,.add 4500 104045 104090,
  .add 31 104166 104090,.add 91088 104164 104090,.add 91089 104163 104090,
  .add 91090 104165 104090,.add 91091 104166 104090]

def sources : List Program := [
  program saveAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program yTransposeAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program yCopyAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program rowsAssignments,NLARootSeedColumnNormalizationProgram.rowsProgram,
  program xTransposeAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def columnNormalizationProgram : Program := chainCode sources 0 size++[.halt]

theorem assignment_lengths : saveAssignments.length=39 ∧ yTransposeAssignments.length=4 ∧
    yCopyAssignments.length=4 ∧ rowsAssignments.length=5 ∧ xTransposeAssignments.length=4 ∧
    restoreAssignments.length=27 := by decide

theorem sources_nonempty : sources ≠ [] := by
  change (program saveAssignments :: _) ≠ []
  exact List.cons_ne_nil _ _

theorem compiled_length : (chainCode sources 0 size).length=size := chainCode_length sources 0 size

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (hTrace : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute columnNormalizationProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size sources_nonempty initial final ticks hp hTrace

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted columnNormalizationProgram s := by
  change (chainCode sources 0 size++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

end NLARootSeedColumnNormalizationAllocatedProgram
end
