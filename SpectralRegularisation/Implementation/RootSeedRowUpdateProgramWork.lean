module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def cacheSlot (i : ℕ) : ℕ := if i=0 then 66700 else i+66686

def differenceBase (s : MachineState) : ℕ :=
  s.indices 31+s.indices 91050+2*(s.indices 0+1)
def descendingBase (s : MachineState) : ℕ := differenceBase s+2*s.indices 0
def transposeBase (s : MachineState) : ℕ := descendingBase s+2*s.indices 0
def rowBase (s : MachineState) : ℕ := transposeBase s+2*(s.indices 0*s.indices 0)
def updatedBase (s : MachineState) : ℕ := rowBase s+2*s.indices 0
def workspaceEnd (s : MachineState) : ℕ := updatedBase s+2*(s.indices 0*s.indices 0)

def captureAssignments : List Assignment := [
  .literal 66740 0,.literal 66741 1,.literal 66742 2,
  .add 66700 0 66740,.add 66701 15 66740,.add 66702 16 66740,
  .add 66703 17 66740,.add 66704 18 66740,.add 66705 19 66740,
  .add 66706 20 66740,.add 66707 21 66740,.add 66708 22 66740,
  .add 66709 23 66740,.add 66710 24 66740,.add 66711 25 66740,
  .add 66712 26 66740,.add 66713 27 66740,.add 66714 28 66740,
  .add 66715 29 66740,.add 66716 30 66740,.add 66717 31 66740,
  .add 66718 91050 66740]

def capacityAssignments : List Assignment := [
  .mul 66733 66700 66700,.mul 66730 66742 66733,.mul 66731 66742 66700,
  .add 66732 66700 66741,.mul 66732 66742 66732,.add 66720 66717 66718,
  .add 66720 66720 66732,.add 66721 66720 66731,.add 66722 66721 66731,
  .add 66723 66722 66730,.add 66724 66723 66731,.add 66725 66724 66730]

def differenceAssignments : List Assignment := [
  .add 0 66731 66740,.add 15 66712 66740,.add 16 66718 66740,.add 17 66720 66740]

def reverseAssignments : List Assignment := [
  .add 0 66700 66740,.add 15 66720 66740,.add 16 66721 66740]

def transposeAssignments : List Assignment := [
  .add 3200 66700 66740,.add 3201 66700 66740,
  .add 3202 66716 66740,.add 3203 66722 66740]

def productAssignments : List Assignment := [
  .add 47000 66700 66740,.add 47001 66741 66740,.add 47002 66722 66740,
  .add 47003 66721 66740,.add 47004 66723 66740]

def copyAssignments : List Assignment := [
  .add 0 66733 66740,.add 15 66702 66740,.add 16 66724 66740]

def updateAssignments : List Assignment := [
  .add 0 66731 66740,.add 15 66702 66740,.add 16 66723 66740,.add 17 66724 66740]

def restoreAssignments : List Assignment := [
  .add 0 66700 66740,.add 15 66701 66740,.add 16 66702 66740,
  .add 17 66703 66740,.add 18 66704 66740,.add 19 66705 66740,
  .add 20 66706 66740,.add 21 66707 66740,.add 22 66708 66740,
  .add 23 66709 66740,.add 24 66710 66740,.add 25 66711 66740,
  .add 26 66712 66740,.add 27 66713 66740,.add 28 66714 66740,
  .add 29 66715 66740,.add 30 66716 66740,.add 31 66717 66740,
  .add 32 66721 66740,.add 33 66723 66740,.add 34 66724 66740,
  .add 35 66725 66740]

def captureProgram : Program := program captureAssignments
def capacityProgram : Program := program capacityAssignments
def differenceSetupProgram : Program := program differenceAssignments
def reverseSetupProgram : Program := program reverseAssignments
def transposeSetupProgram : Program := program transposeAssignments
def productSetupProgram : Program := program productAssignments
def copySetupProgram : Program := program copyAssignments
def updateSetupProgram : Program := program updateAssignments
def restoreProgram : Program := program restoreAssignments

def sources : List Program := [
  captureProgram,capacityProgram,differenceSetupProgram,NLARealWordSubtract.subtractProgram,
  reverseSetupProgram,NLAPolynomialReverseMachine.reverseProgram,transposeSetupProgram,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,productSetupProgram,
  NLAOrdinaryRectangularProductProgram.matrixProgram,copySetupProgram,
  NLAComplexArrayCopy.copyProgram,updateSetupProgram,NLARealWordAdd.addProgram,restoreProgram]

def rowUpdateProgram : Program := stagesProgram sources

structure Cache (initial s : MachineState) : Prop where
  low : ∀ i, i=0 ∨ (15 ≤ i ∧ i ≤ 31) → s.indices (cacheSlot i)=initial.indices i
  fbase : s.indices 66718=initial.indices 91050
  zero : s.indices 66740=0
  one : s.indices 66741=1
  two : s.indices 66742=2

structure Allocated (initial s : MachineState) extends Cache initial s : Prop where
  square : s.indices 66733=initial.indices 0*initial.indices 0
  matrixSpan : s.indices 66730=2*(initial.indices 0*initial.indices 0)
  vectorSpan : s.indices 66731=2*initial.indices 0
  polynomialSpan : s.indices 66732=2*(initial.indices 0+1)
  difference : s.indices 66720=differenceBase initial
  descending : s.indices 66721=descendingBase initial
  transpose : s.indices 66722=transposeBase initial
  row : s.indices 66723=rowBase initial
  updated : s.indices 66724=updatedBase initial
  frontier : s.indices 66725=workspaceEnd initial

structure Layout (s : MachineState) : Prop where
  dimension : 2 ≤ s.indices 0
  h_end : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 31
  polynomial_end : s.indices 26+2*(s.indices 0+1) ≤ s.indices 31
  inverse_end : s.indices 30+2*(s.indices 0*s.indices 0) ≤ s.indices 31

end NLARootSeedRowUpdateMachine
end
