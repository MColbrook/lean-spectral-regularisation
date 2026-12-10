module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsDataWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual fixed program: save/allocate, Y transpose, Xq, Y-transpose*q,
and ordinary publication/restore. All source kernels and jumps are fixed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProductsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 104890 0,.literal 104891 1,.literal 104892 2,
  .add 104800 0 104890,
  .add 104815 15 104890,.add 104816 16 104890,.add 104817 17 104890,
  .add 104818 18 104890,.add 104819 19 104890,.add 104820 20 104890,
  .add 104821 21 104890,.add 104822 22 104890,.add 104823 23 104890,
  .add 104824 24 104890,.add 104825 25 104890,.add 104826 26 104890,
  .add 104827 27 104890,.add 104828 28 104890,.add 104829 29 104890,
  .add 104830 30 104890,.add 104831 31 104890,.add 104832 32 104890,
  .add 104833 33 104890,.add 104834 34 104890,.add 104835 35 104890,
  .add 104845 4500 104890,.add 104861 31 104890,
  .mul 104867 104800 104800,.mul 104868 104867 104892,.mul 104869 104800 104892,
  .add 104862 104861 104868,.add 104863 104862 104869,.add 104864 104863 104869,
  .add 3200 104800 104890,.add 3201 104800 104890,
  .add 3202 91089 104890,.add 3203 104861 104890]

def uAssignments : List Assignment := [
  .add 47000 104800 104890,.add 47001 104891 104890,
  .add 47002 91088 104890,.add 47003 91092 104890,.add 47004 104862 104890]

def rowAssignments : List Assignment := [
  .add 47000 104800 104890,.add 47001 104891 104890,
  .add 47002 104861 104890,.add 47003 91092 104890,.add 47004 104863 104890]

def restoreAssignments : List Assignment := [
  .add 0 104800 104890,
  .add 15 104815 104890,.add 16 104816 104890,.add 17 104817 104890,
  .add 18 104818 104890,.add 19 104819 104890,.add 20 104820 104890,
  .add 21 104821 104890,.add 22 104822 104890,.add 23 104823 104890,
  .add 24 104824 104890,.add 25 104825 104890,.add 26 104826 104890,
  .add 27 104827 104890,.add 28 104828 104890,.add 29 104829 104890,
  .add 30 104830 104890,.add 32 104832 104890,.add 33 104833 104890,
  .add 34 104834 104890,.add 35 104835 104890,.add 4500 104845 104890,
  .add 31 104864 104890,.add 91094 104862 104890,
  .add 91095 104863 104890,.add 91096 104864 104890]

def sources : List Program := [program saveAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,program uAssignments,
  NLAOrdinaryRectangularProductProgram.matrixProgram,program rowAssignments,
  NLAOrdinaryRectangularProductProgram.matrixProgram,program restoreAssignments]

def size : ℕ := (sources.map List.length).sum

def directionProductsProgram : Program := chainCode sources 0 size++[.halt]

theorem assignment_lengths : saveAssignments.length=37 ∧ uAssignments.length=5 ∧
    rowAssignments.length=5 ∧ restoreAssignments.length=26 := by decide

theorem sources_nonempty : sources ≠ [] := by
  change (program saveAssignments :: _) ≠ []
  exact List.cons_ne_nil _ _

theorem compiled_length : (chainCode sources 0 size).length=size := chainCode_length sources 0 size

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (hTrace : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute directionProductsProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size sources_nonempty initial final ticks hp hTrace

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted directionProductsProgram s := by
  change (chainCode sources 0 size++[.halt])[s.pc]?=some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

end NLARootOldPoleDirectionProductsProgram
end
