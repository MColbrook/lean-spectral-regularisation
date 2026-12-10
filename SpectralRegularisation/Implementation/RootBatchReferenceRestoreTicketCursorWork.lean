module

public import SpectralRegularisation.Implementation.RootBatchReferencePairScheduleAddressesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllFineSupportLevelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def savePairRadix:Program:=[.literal 191513 0 1,.add 191514 190368 191513 2,.halt]
def loadPairRadix:Program:=[.literal 191513 0 1,.add 190368 191514 191513 2,.halt]
def savedPairRadix(a:MachineState):MachineState:={a with pc:=2,registers:=Function.update (Function.update a.registers 191513 0) 191514 (a.registers 190368)}
def loadedPairRadix(a:MachineState):MachineState:={a with pc:=2,registers:=Function.update (Function.update a.registers 191513 0) 190368 (a.registers 191514)}
theorem save_pair_radix(a:MachineState)(pc:a.pc=0):
  execute savePairRadix 2 a=some (savedPairRadix a) ∧ Halted savePairRadix (savedPairRadix a):=by
  constructor
  · simp [execute,step,savePairRadix,savedPairRadix,pc]
  · rfl
theorem load_pair_radix(a:MachineState)(pc:a.pc=0):
  execute loadPairRadix 2 a=some (loadedPairRadix a) ∧ Halted loadPairRadix (loadedPairRadix a):=by
  constructor
  · simp [execute,step,loadPairRadix,loadedPairRadix,pc]
  · rfl
def closePairSchedule:=sequenceProgram (program restorePairLevel) loadPairRadix
theorem close_pair_schedule (a:MachineState)(pc:a.pc=0):
  ∃ f,execute closePairSchedule 6 a=some f ∧ Halted closePairSchedule f ∧
    f.indices 31=a.indices 191521 ∧ f.indices 190345=a.indices 192400 ∧ f.registers 190368=a.registers 191514 ∧
    f.memory=a.memory ∧ (∀ q,q∉[31,190345,191529] → f.indices q=a.indices q) ∧
    ∀ q,q∉[191513,190368] → f.registers q=a.registers q:=by
  obtain ⟨setup,hs,_⟩:=program_correct restorePairLevel a pc
  let b:={run restorePairLevel a with pc:=0}
  obtain ⟨go,hg⟩:=load_pair_radix b rfl
  obtain ⟨front,level,ix⟩:=restore_pair_level a
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ setup hs go,halted_sequence _ _ _ hg,front,level,?_,run_memory _ _,ix,?_⟩
  · simp [relocateState,loadedPairRadix,b,run_reals]
  · intro q safe;simp at safe;simp [relocateState,loadedPairRadix,b,run_reals,Function.update_apply,safe]
end NLARootBatch.MomentGeometry
end
