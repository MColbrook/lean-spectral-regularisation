module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorDataWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! One constant program: save/allocation, real one/zero literals, actual
complex fill, normalization arguments, reviewed Norm56, scale product,
ordinary metadata restore. All jumps are fixed compiled labels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 104590 0,.literal 104591 1,.literal 104592 2,.literal 104594 4,
  .add 104500 0 104590,
  .add 104515 15 104590,.add 104516 16 104590,.add 104517 17 104590,
  .add 104518 18 104590,.add 104519 19 104590,.add 104520 20 104590,
  .add 104521 21 104590,.add 104522 22 104590,.add 104523 23 104590,
  .add 104524 24 104590,.add 104525 25 104590,.add 104526 26 104590,
  .add 104527 27 104590,.add 104528 28 104590,.add 104529 29 104590,
  .add 104530 30 104590,.add 104531 31 104590,.add 104532 32 104590,
  .add 104533 33 104590,.add 104534 34 104590,.add 104535 35 104590,
  .add 104545 4500 104590,.add 104550 31 104590,
  .mul 104553 104500 104592,.add 104551 104550 104553,
  .mul 104554 104500 104594,.add 104552 104550 104554]

def literalProgram : Program := [.literal 8 1 1,.literal 9 0 2,
  .indexAdd 16 104550 104590 3,.halt]

def normAssignments : List Assignment := [
  .add 59000 104500 104590,.add 59001 104550 104590,
  .add 59002 104591 104590,.add 59600 104551 104590]

def scalarProgram : Program := [.mul 106150 70 78 1,.halt]

def restoreAssignments : List Assignment := [
  .add 0 104500 104590,
  .add 15 104515 104590,.add 16 104516 104590,.add 17 104517 104590,
  .add 18 104518 104590,.add 19 104519 104590,.add 20 104520 104590,
  .add 21 104521 104590,.add 22 104522 104590,.add 23 104523 104590,
  .add 24 104524 104590,.add 25 104525 104590,.add 26 104526 104590,
  .add 27 104527 104590,.add 28 104528 104590,.add 29 104529 104590,
  .add 30 104530 104590,.add 32 104532 104590,.add 33 104533 104590,
  .add 34 104534 104590,.add 35 104535 104590,.add 4500 104545 104590,
  .add 31 104552 104590,.add 91092 104551 104590,.add 91093 104552 104590]

def sources : List Program := [program saveAssignments,literalProgram,
  NLAComplexConstantFill.fillProgram,program normAssignments,
  NLAVectorNormalizationProgram.normalizationProgram,scalarProgram,program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def flatVectorProgram : Program := chainCode sources 0 size++[.halt]

theorem assignment_lengths : saveAssignments.length=32 ∧ normAssignments.length=4 ∧ restoreAssignments.length=25 := by decide

theorem sources_nonempty : sources ≠ [] := by
  change (program saveAssignments :: _) ≠ []
  exact List.cons_ne_nil _ _

theorem compiled_length : (chainCode sources 0 size).length=size := chainCode_length sources 0 size

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (hTrace : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute flatVectorProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size sources_nonempty initial final ticks hp hTrace

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted flatVectorProgram s := by
  change (chainCode sources 0 size++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

end NLARootSeedFlatVectorProgram
end
