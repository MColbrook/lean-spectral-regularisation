module

public import SpectralRegularisation.Implementation.RootSeedClipKrylovFrameWork
public import SpectralRegularisation.Implementation.RootSeedHessenbergReductionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

/-- Raw ABI n0,H15,U16,V17,bits18,K19,W20,X21,Y22, stored eta88. -/
structure Layout (s : MachineState) : Prop where
  count : 2 ≤ s.indices 0
  hu : s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16
  uv : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17
  vk : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 19
  kw : s.indices 19+2*(s.indices 0*s.indices 0) ≤ s.indices 20
  wx : s.indices 20+2*(s.indices 0*s.indices 0) ≤ s.indices 21
  xy : s.indices 21+2*s.indices 0 ≤ s.indices 22

def captureAssignments : List Assignment := [
  .literal 60209 0,.add 60200 0 60209,.add 60201 15 60209,.add 60202 16 60209,
  .add 60203 17 60209,.add 60204 18 60209,.add 60205 19 60209,
  .add 60206 20 60209,.add 60207 21 60209,.add 60208 22 60209]

def clipSetupAssignments : List Assignment := [
  .add 0 60200 60209,.add 15 60201 60209,.add 16 60205 60209,
  .add 17 60206 60209,.add 18 60207 60209,.add 19 60208 60209]

def restoreAssignments : List Assignment := [
  .add 0 60200 60209,.add 15 60201 60209,.add 16 60202 60209,.add 17 60203 60209,
  .add 18 60204 60209,.add 19 60205 60209,.add 20 60206 60209,
  .add 21 60207 60209,.add 22 60208 60209]

def captureProgram : Program := program captureAssignments
def clipSetupProgram : Program := program clipSetupAssignments
def restoreProgram : Program := program restoreAssignments

def sources : List Program := [captureProgram,NLARootSeedHessenbergPair.outerProgram,
  clipSetupProgram,NLARootSeedClipKrylov.clipKrylovProgram,restoreProgram]

def reductionProgram : Program := stagesProgram sources

def cacheIndex (i : ℕ) : Prop := 60200 ≤ i ∧ i ≤ 60209

structure Cache (initial s : MachineState) : Prop where
  count : s.indices 60200=initial.indices 0
  hbase : s.indices 60201=initial.indices 15
  ubase : s.indices 60202=initial.indices 16
  vbase : s.indices 60203=initial.indices 17
  bits : s.indices 60204=initial.indices 18
  kbase : s.indices 60205=initial.indices 19
  wbase : s.indices 60206=initial.indices 20
  xbase : s.indices 60207=initial.indices 21
  ybase : s.indices 60208=initial.indices 22
  zero : s.indices 60209=0

def beforeClipState (initial s : MachineState) : MachineState :=
  let i:=Function.update s.indices 0 (initial.indices 0)
  let i:=Function.update i 15 (initial.indices 15)
  let i:=Function.update i 16 (initial.indices 19)
  let i:=Function.update i 17 (initial.indices 20)
  let i:=Function.update i 18 (initial.indices 21)
  let i:=Function.update i 19 (initial.indices 22)
  {s with pc:=6,indices:=i}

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

end NLARootSeedReductionMachine
end
