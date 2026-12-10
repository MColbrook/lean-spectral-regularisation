module

public import SpectralRegularisation.Implementation.RootSeedConjugationExecutionWork
public import SpectralRegularisation.Implementation.RootSeedInverseAdapterWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Raw n0,A15,H16,U17,V18,K19,W20,X21,Y22,B23,C24, delta real89. -/
structure Layout (s : MachineState) : Prop where
  count : 2 ≤ s.indices 0
  ah : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16
  hu : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17
  uv : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 18
  vk : s.indices 18+2*(s.indices 0*s.indices 0) ≤ s.indices 19
  kw : s.indices 19+2*(s.indices 0*s.indices 0) ≤ s.indices 20
  wx : s.indices 20+2*(s.indices 0*s.indices 0) ≤ s.indices 21
  xy : s.indices 21+2*s.indices 0 ≤ s.indices 22
  yb : s.indices 22+2*s.indices 0 ≤ s.indices 23
  bc : s.indices 23+2*(s.indices 0*s.indices 0) ≤ s.indices 24

def captureAssignments : List Assignment := [
  .literal 63011 0,.add 63000 0 63011,.add 63001 15 63011,.add 63002 16 63011,
  .add 63003 17 63011,.add 63004 18 63011,.add 63005 19 63011,
  .add 63006 20 63011,.add 63007 21 63011,.add 63008 22 63011,
  .add 63009 23 63011,.add 63010 24 63011]

def conjugationAssignments : List Assignment := [
  .add 0 63000 63011,.add 15 63002 63011,.add 16 63003 63011,.add 17 63004 63011,
  .add 18 63005 63011,.add 19 63006 63011,.add 20 63009 63011]

def vectorAssignments : List Assignment := [
  .add 47000 63000 63011,.literal 47001 1,.add 47002 63004 63011,
  .add 47003 63007 63011,.add 47004 63008 63011]

def inverseAssignments : List Assignment := [
  .add 1300 63000 63011,.add 1301 63006 63011,.add 1302 63010 63011]

def restoreAssignments : List Assignment := [
  .add 0 63000 63011,.add 15 63001 63011,.add 16 63002 63011,.add 17 63003 63011,
  .add 18 63004 63011,.add 19 63005 63011,.add 20 63006 63011,
  .add 21 63007 63011,.add 22 63008 63011,.add 23 63009 63011,.add 24 63010 63011]

def captureProgram : Program := program captureAssignments
def conjugationSetupProgram : Program := program conjugationAssignments
def vectorSetupProgram : Program := program vectorAssignments
def inverseSetupProgram : Program := program inverseAssignments
def restoreProgram : Program := program restoreAssignments

def sources (inverseProgram : Program) : List Program := [
  captureProgram,NLARootSeedInitializedMachine.initializedProgram,
  conjugationSetupProgram,NLARootSeedConjugationMachine.conjugationProgram,
  vectorSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,
  inverseSetupProgram,inverseProgram,restoreProgram]

def basisProgram (inverseProgram : Program) : Program := stagesProgram (sources inverseProgram)

def cacheIndex (i : ℕ) : Prop := 63000 ≤ i ∧ i ≤ 63011

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 63000=initial.indices 0
  abase : s.indices 63001=initial.indices 15
  hbase : s.indices 63002=initial.indices 16
  ubase : s.indices 63003=initial.indices 17
  vbase : s.indices 63004=initial.indices 18
  kbase : s.indices 63005=initial.indices 19
  wbase : s.indices 63006=initial.indices 20
  xbase : s.indices 63007=initial.indices 21
  ybase : s.indices 63008=initial.indices 22
  bbase : s.indices 63009=initial.indices 23
  cbase : s.indices 63010=initial.indices 24
  zero : s.indices 63011=0

def conjugationState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (initial.indices 16)
  let i:=Function.update i 16 (initial.indices 17)
  let i:=Function.update i 17 (initial.indices 18)
  let i:=Function.update i 18 (initial.indices 19)
  let i:=Function.update i 19 (initial.indices 20)
  let i:=Function.update i 20 (initial.indices 23)
  {s with pc:=7,indices:=i}

def restoredState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (initial.indices 15)
  let i:=Function.update i 16 (initial.indices 16)
  let i:=Function.update i 17 (initial.indices 17)
  let i:=Function.update i 18 (initial.indices 18)
  let i:=Function.update i 19 (initial.indices 19)
  let i:=Function.update i 20 (initial.indices 20)
  let i:=Function.update i 21 (initial.indices 21)
  let i:=Function.update i 22 (initial.indices 22)
  let i:=Function.update i 23 (initial.indices 23)
  let i:=Function.update i 24 (initial.indices 24)
  {s with pc:=11,indices:=i}

end NLARootSeedBasisMachine
end
