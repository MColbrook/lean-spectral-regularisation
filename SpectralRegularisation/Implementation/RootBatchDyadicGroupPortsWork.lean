module

public import SpectralRegularisation.Implementation.RootBatchMeasuredDyadicTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

/-- The descriptor's high ports survive all four real products. -/
def columnPort (imaginary : Bool) : ℕ := if imaginary then 132708 else 132707
def biasPort (imaginary : Bool) : ℕ := if imaginary then 132710 else 132709
def vectorPort (imaginary : Bool) : ℕ := if imaginary then 132712 else 132711

def groupIndexArgs (matrixImag vectorImag : Bool) : List Assignment := [
  .literal 131074 0,.add 131022 131074 131074,.add 131012 132702 131074,
  .add 131070 132700 131074,.add 131000 132700 131074,.add 131011 132701 131074,
  .add 131071 (vectorPort vectorImag) 131074,.add 131072 132704 131074,
  .add 131001 (columnPort matrixImag) 131074,.add 131013 (biasPort matrixImag) 131074,
  .add 131073 31 131074,.add 131002 31 131074,.add 131014 31 132700,.add 31 131014 132701]
def groupRealArgs : Program := [.copy 131027 132730 1,.copy 131028 132731 2,.copy 131029 132732 3,
  .literal 131009 1 4,.copy 131010 132731 5,.copy 131015 132732 6,.copy 131016 132733 7,
  .mul 131017 132730 132730 8,.halt]
def assignedReals (a : MachineState) : MachineState :=
  {a with pc:=8,registers:=Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update a.registers 131027 (a.registers 132730))
    131028 (a.registers 132731)) 131029 (a.registers 132732)) 131009 1) 131010 (a.registers 132731))
    131015 (a.registers 132732)) 131016 (a.registers 132733)) 131017 (a.registers 132730*a.registers 132730)}
def productSetup (mi vi : Bool) := sequenceProgram (program (groupIndexArgs mi vi)) groupRealArgs
def assigned (mi vi : Bool) (a : MachineState) :=
  relocateState (program (groupIndexArgs mi vi)).length (assignedReals {run (groupIndexArgs mi vi) a with pc:=0})

theorem product_setup (mi vi : Bool) (a : MachineState) (pc : a.pc=0) :
    execute (productSetup mi vi) 23 a=some (assigned mi vi a) ∧
      Halted (productSetup mi vi) (assigned mi vi a) := by
  let b:=run (groupIndexArgs mi vi) a
  obtain ⟨ex,hh,_⟩:=program_correct (groupIndexArgs mi vi) a pc
  have e : execute groupRealArgs 8 {b with pc:=0}=some (assignedReals {b with pc:=0}):=by
    simp [execute,step,groupRealArgs,assignedReals]
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex hh e,halted_sequence _ _ _ (show Halted groupRealArgs (assignedReals {b with pc:=0}) from rfl)⟩

structure QueryConfig (mi vi : Bool) (a b : MachineState) : Prop where
  zero : b.indices 131074=0
  secondZero : b.indices 131022=0
  precision : b.indices 131012=a.indices 132702
  count : b.indices 131070=a.indices 132700
  dim : b.indices 131000=a.indices 132700
  height : b.indices 131011=a.indices 132701
  vector : b.indices 131071=a.indices (vectorPort vi)
  stride : b.indices 131072=a.indices 132704
  col : b.indices 131001=a.indices (columnPort mi)
  bias : b.indices 131013=a.indices (biasPort mi)
  first : b.indices 131073=a.indices 31
  input : b.indices 131002=a.indices 31
  output : b.indices 131014=a.indices 31+a.indices 132700
  frontier : b.indices 31=a.indices 31+a.indices 132700+a.indices 132701
  mesh : b.registers 131027=a.registers 132730
  mantissa : b.registers 131028=a.registers 132731
  radix : b.registers 131029=a.registers 132732
  unit : b.registers 131009=1
  bound : b.registers 131010=a.registers 132731
  packedRadix : b.registers 131015=a.registers 132732
  place : b.registers 131016=a.registers 132733
  outputScale : b.registers 131017=a.registers 132730*a.registers 132730
  memory : b.memory=a.memory

theorem assigned_config (mi vi : Bool) (a : MachineState) : QueryConfig mi vi a (assigned mi vi a) := by
  cases mi <;> cases vi <;> constructor <;>
    simp [assigned,assignedReals,groupIndexArgs,columnPort,biasPort,vectorPort,relocateState,
      run,applyAssignment,destination,value]
end NLARootBatch.Packed
end
