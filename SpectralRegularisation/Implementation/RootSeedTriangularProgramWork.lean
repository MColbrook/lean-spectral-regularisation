module

public import SpectralRegularisation.Implementation.RootSeedDualRowsRootWork
public import SpectralRegularisation.Implementation.RootSeedOrdinaryMatrixProductWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramRootWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork
public import SpectralRegularisation.Implementation.MatrixConjugateTransposeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Fixed physical GS, U transpose, explicit dual W and T=W*H*U.
Original low matrix metadata, including H34, are saved before GS. All
matrix products use the existing direct cubic ordinary-word kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def saveAssignments : List Assignment := [
  .literal 94090 0,.literal 94091 1,.literal 94092 2,
  .add 94200 0 94090,
  .add 94215 15 94090,.add 94216 16 94090,.add 94217 17 94090,
  .add 94218 18 94090,.add 94219 19 94090,.add 94220 20 94090,
  .add 94221 21 94090,.add 94222 22 94090,.add 94223 23 94090,
  .add 94224 24 94090,.add 94225 25 94090,.add 94226 26 94090,
  .add 94227 27 94090,.add 94228 28 94090,.add 94229 29 94090,
  .add 94230 30 94090,.add 94231 31 94090,.add 94232 32 94090,
  .add 94233 33 94090,.add 94234 34 94090,.add 94235 35 94090,
  .add 94245 4500 94090]

def storageAssignments : List Assignment := [
  .add 94161 91061 94090,.add 94163 91062 94090,
  .mul 94107 94200 94200,.mul 94108 94107 94092,
  .add 94164 94163 94108,.add 94167 94164 94108,
  .add 94165 94167 94108,.add 94166 94165 94108,
  .add 3200 94200 94090,.add 3201 94200 94090,
  .add 3202 94161 94090,.add 3203 94163 94090]

def conjugateAssignments : List Assignment := [
  .add 0 94200 94090,.add 16 94163 94090,.add 17 94164 94090]

def rowsAssignments : List Assignment := [
  .add 94620 94200 94090,.add 94621 94161 94090,.add 94622 94164 94090]

def firstProductAssignments : List Assignment := [
  .add 47000 94200 94090,.add 47001 94200 94090,
  .add 47002 94164 94090,.add 47003 94234 94090,.add 47004 94167 94090]

def secondProductAssignments : List Assignment := [
  .add 47000 94200 94090,.add 47001 94200 94090,
  .add 47002 94167 94090,.add 47003 94163 94090,.add 47004 94165 94090]

def restoreAssignments : List Assignment := [
  .add 0 94200 94090,
  .add 15 94215 94090,.add 16 94216 94090,.add 17 94217 94090,
  .add 18 94218 94090,.add 19 94219 94090,.add 20 94220 94090,
  .add 21 94221 94090,.add 22 94222 94090,.add 23 94223 94090,
  .add 24 94224 94090,.add 25 94225 94090,.add 26 94226 94090,
  .add 27 94227 94090,.add 28 94228 94090,.add 29 94229 94090,
  .add 30 94230 94090,.add 32 94232 94090,.add 33 94233 94090,
  .add 34 94234 94090,.add 35 94235 94090,.add 4500 94245 94090,
  .add 31 94166 94090,.add 91063 94163 94090,.add 91064 94164 94090,
  .add 91065 94165 94090,.add 91066 94166 94090]

def sources : List Program := [
  program saveAssignments,NLARootSeedPhysicalGramProgram.gramProgram,
  program storageAssignments,NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program conjugateAssignments,NLAMatrixConjugateTranspose.transposeProgram,
  program rowsAssignments,NLARootSeedDualRowsProgram.dualRowsProgram,
  program firstProductAssignments,NLAOrdinaryRectangularProductProgram.matrixProgram,
  program secondProductAssignments,NLAOrdinaryRectangularProductProgram.matrixProgram,
  program restoreAssignments]

def size : ℕ := (sources.map List.length).sum
def triangularProgram : Program := chainCode sources 0 size ++ [.halt]

theorem assignment_lengths : saveAssignments.length=26 ∧ storageAssignments.length=12 ∧
    conjugateAssignments.length=3 ∧ rowsAssignments.length=3 ∧ firstProductAssignments.length=5 ∧
    secondProductAssignments.length=5 ∧ restoreAssignments.length=27 := by decide

theorem compiled_length : (chainCode sources 0 size).length = size := chainCode_length sources 0 size

theorem sources_nonempty : sources ≠ [] := by
  change (program saveAssignments :: _) ≠ []
  exact List.cons_ne_nil _ _

theorem chain_executes {initial final : MachineState} {ticks : ℕ}
    (hTrace : ChainExecution sources initial ticks final) (hp : initial.pc=0) :
    execute triangularProgram ticks initial=some {final with pc:=size} :=
  NLARootChargedChainEndpoint.chain_executes sources size sources_nonempty initial final ticks hp hTrace

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted triangularProgram s := by
  change (chainCode sources 0 size ++ [.halt])[s.pc]? = some .halt
  rw [hp]
  simpa only [List.append_nil,compiled_length] using instruction_at_prefix (chainCode sources 0 size) [] .halt

end NLARootSeedTriangularProgram
end
