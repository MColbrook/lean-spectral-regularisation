module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicWorkspaceWork
public import SpectralRegularisation.Implementation.RootSeedMonicTableOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Only the existing n/A/H/U/V/K/W/X/Y/B/C ABI is read; E/P are computed in scratch. -/
def captureAssignments : List Assignment := [
  .literal 65013 0,.literal 65014 2,.add 65000 0 65013,
  .add 65001 15 65013,.add 65002 16 65013,.add 65003 17 65013,.add 65004 18 65013,
  .add 65005 19 65013,.add 65006 20 65013,.add 65007 21 65013,
  .add 65008 22 65013,.add 65009 23 65013,.add 65010 24 65013,
  .mul 65011 65000 65000,.mul 65011 65011 65014,.add 65011 65010 65011,
  .add 65012 65000 65000,.add 65012 65011 65012]

def productAssignments : List Assignment := [
  .add 47000 65000 65013,.literal 47001 1,.add 47002 65010 65013,
  .add 47003 65008 65013,.add 47004 65011 65013]

def monicAssignments : List Assignment := [
  .add 0 65000 65013,.add 15 65011 65013,.add 16 65012 65013]

def restoreAssignments : List Assignment := [
  .add 0 65000 65013,.add 15 65001 65013,.add 16 65002 65013,.add 17 65003 65013,
  .add 18 65004 65013,.add 19 65005 65013,.add 20 65006 65013,
  .add 21 65007 65013,.add 22 65008 65013,.add 23 65009 65013,.add 24 65010 65013,
  .add 25 65011 65013,.add 26 65012 65013]

def captureProgram : Program := program captureAssignments
def productSetupProgram : Program := program productAssignments
def monicSetupProgram : Program := program monicAssignments
def restoreProgram : Program := program restoreAssignments

def sources (inverseProgram : Program) : List Program := [
  captureProgram,NLARootSeedBasisMachine.basisProgram inverseProgram,
  productSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,
  monicSetupProgram,NLARootSeedMonicTableMachine.monicProgram,restoreProgram]

def characteristicProgram (inverseProgram : Program) : Program :=stagesProgram (sources inverseProgram)

def cacheIndex (i : ℕ) : Prop :=65000 ≤ i ∧ i ≤ 65014

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 65000=initial.indices 0
  abase : s.indices 65001=initial.indices 15
  hbase : s.indices 65002=initial.indices 16
  ubase : s.indices 65003=initial.indices 17
  vbase : s.indices 65004=initial.indices 18
  kbase : s.indices 65005=initial.indices 19
  wbase : s.indices 65006=initial.indices 20
  xbase : s.indices 65007=initial.indices 21
  ybase : s.indices 65008=initial.indices 22
  bbase : s.indices 65009=initial.indices 23
  cbase : s.indices 65010=initial.indices 24
  ebase : s.indices 65011=coefficientBase initial
  pbase : s.indices 65012=tableBase initial
  zero : s.indices 65013=0
  two : s.indices 65014=2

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
  let i:=Function.update i 25 (coefficientBase initial)
  let i:=Function.update i 26 (tableBase initial)
  {s with pc:=13,indices:=i}

def monicState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (coefficientBase initial)
  let i:=Function.update i 16 (tableBase initial)
  {s with pc:=3,indices:=i}

end NLARootSeedCharacteristicMachine
end
