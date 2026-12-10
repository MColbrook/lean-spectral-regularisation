module

public import SpectralRegularisation.Implementation.RootSeedPrecisionExecutionWork
public import SpectralRegularisation.Implementation.RootSeedIdentityExecutionWork
public import SpectralRegularisation.Implementation.RootSeedReductionExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Raw ABI n0,A15,H16,U17,V18,K19,W20,X21,Y22, delta real89. -/
structure Layout (s : MachineState) : Prop where
  count : 2 ≤ s.indices 0
  ah : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16
  hu : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17
  uv : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 18
  vk : s.indices 18+2*(s.indices 0*s.indices 0) ≤ s.indices 19
  kw : s.indices 19+2*(s.indices 0*s.indices 0) ≤ s.indices 20
  wx : s.indices 20+2*(s.indices 0*s.indices 0) ≤ s.indices 21
  xy : s.indices 21+2*s.indices 0 ≤ s.indices 22

def chosenBits (n : ℕ) : ℕ := Nat.clog 2 (NLARootSeedPrecisionMachine.targetQ n)

def captureAssignments : List Assignment := [
  .literal 61009 0,.add 61000 0 61009,.add 61001 15 61009,.add 61002 16 61009,
  .add 61003 17 61009,.add 61004 18 61009,.add 61005 19 61009,
  .add 61006 20 61009,.add 61007 21 61009,.add 61008 22 61009]

def copyAHAssignments : List Assignment := [
  .add 61010 18 61009,.mul 0 61000 61000,.add 15 61001 61009,.add 16 61002 61009]

def identityUAssignments : List Assignment := [
  .add 0 61000 61009,.add 16 61003 61009]

def copyUVAssignments : List Assignment := [
  .mul 0 61000 61000,.add 15 61003 61009,.add 16 61004 61009]

def reductionAssignments : List Assignment := [
  .add 0 61000 61009,.add 15 61002 61009,.add 16 61003 61009,.add 17 61004 61009,
  .add 18 61010 61009,.add 19 61005 61009,.add 20 61006 61009,
  .add 21 61007 61009,.add 22 61008 61009]

def restoreAssignments : List Assignment := [
  .add 0 61000 61009,.add 15 61001 61009,.add 16 61002 61009,.add 17 61003 61009,
  .add 18 61004 61009,.add 19 61005 61009,.add 20 61006 61009,
  .add 21 61007 61009,.add 22 61008 61009]

def captureProgram : Program := program captureAssignments
def copyAHSetupProgram : Program := program copyAHAssignments
def identityUSetupProgram : Program := program identityUAssignments
def copyUVSetupProgram : Program := program copyUVAssignments
def reductionSetupProgram : Program := program reductionAssignments
def restoreProgram : Program := program restoreAssignments

def etaSetupProgram : Program := [.literal 0 (1/128) 1,.mul 88 89 0 2,.halt]

def arraySources : List Program := [
  captureProgram,NLARootSeedPrecisionMachine.precisionProgram,
  copyAHSetupProgram,NLAComplexArrayCopy.copyProgram,
  identityUSetupProgram,NLARootSeedIdentityMachine.identityProgram,
  copyUVSetupProgram,NLAComplexArrayCopy.copyProgram]

def arrayProgram : Program := stagesProgram arraySources

def preparationSources : List Program := [arrayProgram,reductionSetupProgram,etaSetupProgram]

def preparationProgram : Program := stagesProgram preparationSources

def sources : List Program := [
  preparationProgram,NLARootSeedReductionMachine.reductionProgram,restoreProgram]

def initializedProgram : Program := stagesProgram sources

def cacheIndex (i : ℕ) : Prop := 61000 ≤ i ∧ i ≤ 61009

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 61000=initial.indices 0
  abase : s.indices 61001=initial.indices 15
  hbase : s.indices 61002=initial.indices 16
  ubase : s.indices 61003=initial.indices 17
  vbase : s.indices 61004=initial.indices 18
  kbase : s.indices 61005=initial.indices 19
  wbase : s.indices 61006=initial.indices 20
  xbase : s.indices 61007=initial.indices 21
  ybase : s.indices 61008=initial.indices 22
  zero : s.indices 61009=0

def etaState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 0 (1/128)
  let r:=Function.update r 88 (s.registers 89*(1/128))
  {s with pc:=2,registers:=r}

def reductionState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (initial.indices 16)
  let i:=Function.update i 16 (initial.indices 17)
  let i:=Function.update i 17 (initial.indices 18)
  let i:=Function.update i 18 (chosenBits (initial.indices 0))
  let i:=Function.update i 19 (initial.indices 19)
  let i:=Function.update i 20 (initial.indices 20)
  let i:=Function.update i 21 (initial.indices 21)
  let i:=Function.update i 22 (initial.indices 22)
  {s with pc:=9,indices:=i}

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
  {s with pc:=9,indices:=i}

end NLARootSeedInitializedMachine
end
