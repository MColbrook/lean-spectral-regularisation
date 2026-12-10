module

public import SpectralRegularisation.Implementation.RootSeedKrylovKernelWork
public import SpectralRegularisation.Implementation.RootSeedKrylovLayoutWork
public import SpectralRegularisation.Implementation.RootSeedKrylovWordBridgeWork
public import SpectralRegularisation.Implementation.IdentityPaddingDiagonalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedIdentityMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def captureAssignments : List Assignment := [
  .literal 60502 0,.add 60500 0 60502,.add 60501 16 60502]

def diagonalAssignments : List Assignment := [
  .add 0 60500 60502,.add 1 60502 60502,.add 17 60501 60502]

def restoreAssignments : List Assignment := [.add 0 60500 60502,.add 16 60501 60502]

def captureProgram : Program := program captureAssignments

def fillSetupProgram : Program := [
  .literal 8 0 1,.literal 9 0 2,.indexMul 0 60500 60500 3,.indexAdd 16 60501 60502 4,.halt]

def diagonalSetupProgram : Program := program diagonalAssignments
def restoreProgram : Program := program restoreAssignments

def sources : List Program := [captureProgram,fillSetupProgram,NLAComplexConstantFill.fillProgram,
  diagonalSetupProgram,NLAIdentityPaddingDiagonal.diagonalProgram,restoreProgram]

def identityProgram : Program := stagesProgram sources

def fillSetupState (s : MachineState) : MachineState :=
  let r:=Function.update (Function.update s.registers 8 0) 9 0
  let i:=Function.update s.indices 0 (s.indices 60500*s.indices 60500)
  let i:=Function.update i 16 (s.indices 60501+s.indices 60502)
  {s with pc:=4,registers:=r,indices:=i}

def cacheIndex (i : ℕ) : Prop := 60500 ≤ i ∧ i ≤ 60502

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 60500=initial.indices 0
  base : s.indices 60501=initial.indices 16
  zero : s.indices 60502=0

end NLARootSeedIdentityMachine
end
