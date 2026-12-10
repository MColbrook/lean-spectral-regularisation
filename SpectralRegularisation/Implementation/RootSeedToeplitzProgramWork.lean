module

public import SpectralRegularisation.Implementation.RootSeedToeplitzKernelWork
public import SpectralRegularisation.Implementation.RootSeedStageCompositionWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def captureAssignments : List Assignment := [
  .literal 66003 0,.literal 66004 1,.literal 66005 2,
  .add 66000 0 66003,.add 66001 15 66003,.add 66002 16 66003,.literal 66006 0]
def rowAssignments : List Assignment := [
  .sub 0 66000 66006,.add 15 66001 66003,.mul 66010 66000 66006,
  .add 66010 66010 66006,.mul 66010 66005 66010,.add 16 66002 66010]
def advanceAssignments : List Assignment := [.add 66006 66006 66004]
def restoreAssignments : List Assignment := [
  .add 0 66000 66003,.add 15 66001 66003,.add 16 66002 66003]
def captureProgram : Program := program captureAssignments
def rowSetupProgram : Program := program rowAssignments
def advanceProgram : Program := program advanceAssignments
def restoreProgram : Program := program restoreAssignments
def fillSetupProgram : Program := [
  .indexMul 0 66000 66000 1,.indexAdd 16 66002 66003 2,
  .literal 8 0 3,.literal 9 0 4,.halt]
def headerSources : List Program :=
  [captureProgram,fillSetupProgram,NLAComplexConstantFill.fillProgram]
def headerProgram : Program := stagesProgram headerSources
def bodySources : List Program :=
  [rowSetupProgram,NLAComplexArrayCopy.copyProgram,advanceProgram]
def bodyProgram : Program := stagesProgram bodySources
def loopHaltPc : ℕ := 1+bodyProgram.length
def loopBefore : Program := [.indexBranchLT 66006 66000 1 loopHaltPc]
def loopProgram : Program := embedProgram loopBefore bodyProgram [.halt] (.copy 0 0 0)
def sources : List Program := [headerProgram,loopProgram,restoreProgram]
def upperProgram : Program := stagesProgram sources

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 66000=initial.indices 0
  source : s.indices 66001=initial.indices 15
  target : s.indices 66002=initial.indices 16
  zero : s.indices 66003=0
  one : s.indices 66004=1
  two : s.indices 66005=2

def rowTarget (initial : MachineState) (j : ℕ) : ℕ :=
  initial.indices 16+2*(initial.indices 0*j+j)

def upperWords (N source : ℕ) (memory : ℕ → ℝ) : CMatrix N :=
  fun row col => if row.val ≤ col.val then
    NLAPolynomialDegree.readComplex memory source (col.val-row.val) else 0

end NLARootSeedToeplitzMachine
end
