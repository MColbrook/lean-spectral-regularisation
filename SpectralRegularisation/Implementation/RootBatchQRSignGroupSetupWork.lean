module

public import SpectralRegularisation.Implementation.RootBatchQRSignCoordinateQueryWork
public import SpectralRegularisation.Implementation.RootBatchQRCallSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def signGroupCols (imag : Bool):ℕ:=if imag then 179004 else 179003
def signGroupBias (imag : Bool):ℕ:=if imag then 179006 else 179005
def signGroupOut (a : MachineState) (imag : Bool):ℕ:=a.indices 179009+(if imag then a.indices 179001 else 0)
def signGroupArgs (imag : Bool):List Assignment:=[
  .literal 179019 0,.add 131000 179000 179019,.add 131011 179001 179019,.add 131012 179002 179019,.literal 131022 0,
  .add 131001 (signGroupCols imag) 179019,.add 131013 (signGroupBias imag) 179019,
  .add 131002 179007 179019,.add 131023 179008 179019,.add 131014 179009 (if imag then 179001 else 179019)]
def signGroupRealPorts : Program:=[.copy 131010 179000 1,.copy 131015 179001 2,.copy 131016 179002 3,.copy 131024 179003 4,.halt]
def routedSignGroup (a : MachineState) : MachineState:=
  {a with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update a.registers
    131010 (a.registers 179000)) 131015 (a.registers 179001)) 131016 (a.registers 179002)) 131024 (a.registers 179003)}
def signGroupSetup (imag : Bool):=sequenceProgram (program (signGroupArgs imag)) signGroupRealPorts
def signGroupInput (a : MachineState) (imag : Bool):MachineState:=
  {routedSignGroup (run (signGroupArgs imag) a) with pc:=0}

theorem sign_group_setup (a : MachineState) (pc : a.pc=0) (imag : Bool) :
    ∃ f,execute (signGroupSetup imag) 15 a=some f ∧ Halted (signGroupSetup imag) f ∧
      {f with pc:=0}=signGroupInput a imag:=by
  obtain ⟨go,hh,_⟩:=program_correct (signGroupArgs imag) a pc
  let c:={run (signGroupArgs imag) a with pc:=0}
  have ex : execute signGroupRealPorts 4 c=some (routedSignGroup c):=by simp [signGroupRealPorts,routedSignGroup,execute,step,c]
  have stop : Halted signGroupRealPorts (routedSignGroup c):=rfl
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ stop,rfl⟩

theorem sign_group_keys (a : MachineState) (imag : Bool) :
    let c:=signGroupInput a imag
    c.indices 131000=a.indices 179000 ∧ c.indices 131011=a.indices 179001 ∧ c.indices 131012=a.indices 179002 ∧ c.indices 131022=0 ∧
    c.indices 131001=a.indices (signGroupCols imag) ∧ c.indices 131013=a.indices (signGroupBias imag) ∧ c.indices 131002=a.indices 179007 ∧
    c.indices 131023=a.indices 179008 ∧ c.indices 131014=signGroupOut a imag ∧
    c.registers 131010=a.registers 179000 ∧ c.registers 131015=a.registers 179001 ∧ c.registers 131016=a.registers 179002 ∧
    c.registers 131024=a.registers 179003 ∧ c.memory=a.memory:=by
  cases imag <;> simp [signGroupInput,routedSignGroup,signGroupArgs,signGroupCols,signGroupBias,signGroupOut,run,applyAssignment,destination,value]
end NLARootBatch.Packed
end
