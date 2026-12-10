module

public import SpectralRegularisation.Implementation.RootSeedConjugationKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Raw n0,H15,U16,V17,K18,W19,B20; writes W=V*K and B=V*H*U. -/
structure Layout (s : MachineState) : Prop where
  hu : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16
  uv : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17
  vk : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 18
  kw : s.indices 18+2*(s.indices 0*s.indices 0) ≤ s.indices 19
  wb : s.indices 19+2*(s.indices 0*s.indices 0) ≤ s.indices 20

def captureAssignments : List Assignment := [
  .literal 62007 0,.add 62000 0 62007,.add 62001 15 62007,.add 62002 16 62007,
  .add 62003 17 62007,.add 62004 18 62007,.add 62005 19 62007,.add 62006 20 62007]

def firstAssignments : List Assignment := [
  .add 47000 62000 62007,.add 47001 62000 62007,.add 47002 62003 62007,
  .add 47003 62001 62007,.add 47004 62005 62007]

def secondAssignments : List Assignment := [
  .add 47000 62000 62007,.add 47001 62000 62007,.add 47002 62005 62007,.add 47003 62002 62007,.add 47004 62006 62007]

def thirdAssignments : List Assignment := [
  .add 47000 62000 62007,.add 47001 62000 62007,.add 47002 62003 62007,.add 47003 62004 62007,.add 47004 62005 62007]

def restoreAssignments : List Assignment := [
  .add 0 62000 62007,.add 15 62001 62007,.add 16 62002 62007,.add 17 62003 62007,
  .add 18 62004 62007,.add 19 62005 62007,.add 20 62006 62007]

def captureProgram : Program := program captureAssignments
def firstSetupProgram : Program := program firstAssignments
def secondSetupProgram : Program := program secondAssignments
def thirdSetupProgram : Program := program thirdAssignments
def restoreProgram : Program := program restoreAssignments

def sources : List Program := [
  captureProgram,firstSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,
  secondSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,
  thirdSetupProgram,NLAOrdinaryRectangularProductProgram.matrixProgram,restoreProgram]

def conjugationProgram : Program := stagesProgram sources

def cacheIndex (i : ℕ) : Prop := 62000 ≤ i ∧ i ≤ 62007

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 62000=initial.indices 0
  hbase : s.indices 62001=initial.indices 15
  ubase : s.indices 62002=initial.indices 16
  vbase : s.indices 62003=initial.indices 17
  kbase : s.indices 62004=initial.indices 18
  wbase : s.indices 62005=initial.indices 19
  bbase : s.indices 62006=initial.indices 20
  zero : s.indices 62007=0

def restoredState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (initial.indices 15)
  let i:=Function.update i 16 (initial.indices 16)
  let i:=Function.update i 17 (initial.indices 17)
  let i:=Function.update i 18 (initial.indices 18)
  let i:=Function.update i 19 (initial.indices 19)
  let i:=Function.update i 20 (initial.indices 20)
  {s with pc:=7,indices:=i}

end NLARootSeedConjugationMachine
end
