module

public import SpectralRegularisation.Implementation.RootSeedToeplitzExecutionWork

@[expose] public section

/-! Actual reverse-then-upper-table assembly from raw coefficient words.
Source coefficients are an intermediate array, never an execution oracle.
The final seeded endpoint will compute that array before this routine. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def captureAssignments : List Assignment := [
  .literal 66304 0,.literal 66305 1,
  .add 66300 0 66304,.add 66301 15 66304,.add 66302 16 66304,
  .add 66303 17 66304,.add 0 66300 66305]

def upperAssignments : List Assignment := [
  .add 0 66300 66304,.add 15 66302 66304,.add 16 66303 66304]

def restoreAssignments : List Assignment := [
  .add 0 66300 66304,.add 15 66301 66304,.add 16 66302 66304,
  .add 17 66303 66304]

def captureProgram : Program := program captureAssignments
def upperSetupProgram : Program := program upperAssignments
def restoreProgram : Program := program restoreAssignments

def sources : List Program := [
  captureProgram,NLAPolynomialReverseMachine.reverseProgram,
  upperSetupProgram,NLARootSeedToeplitzMachine.upperProgram,restoreProgram]

def coefficientUpperProgram : Program := stagesProgram sources

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 66300=initial.indices 0
  source : s.indices 66301=initial.indices 15
  reverse : s.indices 66302=initial.indices 16
  upper : s.indices 66303=initial.indices 17
  zero : s.indices 66304=0
  one : s.indices 66305=1

def Outside (initial : MachineState) (addr : ℕ) : Prop :=
  (addr < initial.indices 16 ∨ initial.indices 16+2*(initial.indices 0+1) ≤ addr) ∧
  (addr < initial.indices 17 ∨ initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ addr)

end NLARootSeedCoefficientUpperMachine
end
