module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperExecutionWork
public import SpectralRegularisation.Implementation.RootSeedInverseWorkspaceBoundsWork
public import SpectralRegularisation.Implementation.RootSeedConjugationKernelWork
public import SpectralRegularisation.Implementation.RootSeedInverseAdapterWork

@[expose] public section

/-! A fixed post-characteristic coefficient-matrix routine. Every new buffer
is allocated from raw size and existing pointers by natural arithmetic.
The inverse and its scheme parameters are chosen once before runtime data. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def polynomialFrontier (q R n left right : ℕ) : ℕ :=
  left+right+4*n*n+NLARootSeedInverseWorkspace.workspaceCoefficient q R*(n+1)^2

def reverseBase (q R : ℕ) (s : MachineState) : ℕ :=
  polynomialFrontier q R (s.indices 0) (s.indices 20) (s.indices 24)
def upperBase (q R : ℕ) (s : MachineState) : ℕ := reverseBase q R s+2*(s.indices 0+1)
def productBase (q R : ℕ) (s : MachineState) : ℕ := upperBase q R s+2*(s.indices 0*s.indices 0)
def inverseBase (q R : ℕ) (s : MachineState) : ℕ := productBase q R s+2*(s.indices 0*s.indices 0)
def workspaceEnd (q R : ℕ) (s : MachineState) : ℕ :=
  polynomialFrontier q R (s.indices 0) (productBase q R s) (inverseBase q R s)

def captureAssignments (q R : ℕ) : List Assignment := [
  .literal 66540 0,.literal 66541 1,.literal 66542 2,
  .literal 66543 (NLARootSeedInverseWorkspace.workspaceCoefficient q R),
  .add 66500 0 66540,.add 66501 15 66540,.add 66502 16 66540,.add 66503 17 66540,
  .add 66504 18 66540,.add 66505 19 66540,.add 66506 20 66540,.add 66507 21 66540,
  .add 66508 22 66540,.add 66509 23 66540,.add 66510 24 66540,.add 66511 25 66540,
  .add 66512 26 66540]

def capacityAssignments : List Assignment := [
  .mul 66530 66500 66500,.mul 66530 66542 66530,
  .add 66531 66500 66541,.mul 66532 66542 66531,
  .mul 66533 66531 66531,.mul 66533 66543 66533,
  .add 66534 66506 66510,.add 66534 66534 66530,.add 66534 66534 66530,
  .add 66513 66534 66533,.add 66514 66513 66532,
  .add 66515 66514 66530,.add 66516 66515 66530,
  .add 66517 66515 66516,.add 66517 66517 66530,.add 66517 66517 66530,
  .add 66517 66517 66533]

def upperAssignments : List Assignment := [
  .add 0 66500 66540,.add 15 66512 66540,.add 16 66513 66540,.add 17 66514 66540]
def productAssignments : List Assignment := [
  .add 47000 66500 66540,.add 47001 66500 66540,.add 47002 66505 66540,
  .add 47003 66514 66540,.add 47004 66515 66540]
def inverseAssignments : List Assignment := [
  .add 1300 66500 66540,.add 1301 66515 66540,.add 1302 66516 66540]
def restoreAssignments : List Assignment := [
  .add 0 66500 66540,.add 15 66501 66540,.add 16 66502 66540,.add 17 66503 66540,
  .add 18 66504 66540,.add 19 66505 66540,.add 20 66506 66540,.add 21 66507 66540,
  .add 22 66508 66540,.add 23 66509 66540,.add 24 66510 66540,.add 25 66511 66540,
  .add 26 66512 66540,.add 27 66513 66540,.add 28 66514 66540,.add 29 66515 66540,
  .add 30 66516 66540,.add 31 66517 66540]

def captureProgram (q R : ℕ) : Program := program (captureAssignments q R)
def capacityProgram : Program := program capacityAssignments
def upperSetupProgram : Program := program upperAssignments
def productSetupProgram : Program := program productAssignments
def inverseSetupProgram : Program := program inverseAssignments
def restoreProgram : Program := program restoreAssignments

def sources (q R : ℕ) (inverseProgram : Program) : List Program := [
  captureProgram q R,capacityProgram,upperSetupProgram,
  NLARootSeedCoefficientUpperMachine.coefficientUpperProgram,productSetupProgram,
  NLAOrdinaryRectangularProductProgram.matrixProgram,inverseSetupProgram,
  inverseProgram,restoreProgram]
def coefficientMatrixProgram (q R : ℕ) (inverseProgram : Program) : Program :=
  stagesProgram (sources q R inverseProgram)

structure Cache (q R : ℕ) (initial s : MachineState) : Prop where
  count : s.indices 66500=initial.indices 0
  abase : s.indices 66501=initial.indices 15
  hbase : s.indices 66502=initial.indices 16
  ubase : s.indices 66503=initial.indices 17
  vbase : s.indices 66504=initial.indices 18
  kbase : s.indices 66505=initial.indices 19
  qbase : s.indices 66506=initial.indices 20
  xbase : s.indices 66507=initial.indices 21
  ybase : s.indices 66508=initial.indices 22
  bbase : s.indices 66509=initial.indices 23
  cbase : s.indices 66510=initial.indices 24
  ebase : s.indices 66511=initial.indices 25
  pbase : s.indices 66512=initial.indices 26
  zero : s.indices 66540=0
  one : s.indices 66541=1
  two : s.indices 66542=2
  coefficient : s.indices 66543=NLARootSeedInverseWorkspace.workspaceCoefficient q R

structure Allocated (q R : ℕ) (initial s : MachineState) extends Cache q R initial s : Prop where
  reverse : s.indices 66513=reverseBase q R initial
  upper : s.indices 66514=upperBase q R initial
  product : s.indices 66515=productBase q R initial
  inverse : s.indices 66516=inverseBase q R initial
  frontier : s.indices 66517=workspaceEnd q R initial

structure Layout (q R : ℕ) (s : MachineState) : Prop where
  dimension : 2 ≤ s.indices 0
  polynomial_end : s.indices 26+2*(s.indices 0+1) ≤ reverseBase q R s
  krylov_end : s.indices 19+2*(s.indices 0*s.indices 0) ≤ reverseBase q R s

end NLARootSeedCoefficientMatrixMachine
end
