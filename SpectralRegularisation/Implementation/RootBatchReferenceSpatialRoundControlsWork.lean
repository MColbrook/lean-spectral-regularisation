module

public import SpectralRegularisation.Implementation.RootBatchReferenceBuildOneSpatialLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def saveOuterLevel:List Assignment:=[.literal 190473 0,.add 190470 180012 190473,.add 190471 181220 190473,
  .add 190472 183048 190473,.add 190345 181220 190473]
def restoreOuterLevel:List Assignment:=[.add 180012 190470 190473,.add 181220 190471 190473,.add 183048 190472 190473]
def doubleGridRadix:Program:=[.add 190368 190368 190368 1,.halt]
def finishOuterLevel:=sequenceProgram (program restoreOuterLevel) doubleGridRadix
def spatialRound:=sequenceProgram (program saveOuterLevel) (sequenceProgram buildOneSpatialLevel finishOuterLevel)

theorem save_outer_level (a:MachineState):
    let b:=run saveOuterLevel a
    b.indices 190470=a.indices 180012 ∧ b.indices 190471=a.indices 181220 ∧ b.indices 190472=a.indices 183048 ∧
      b.indices 190473=0 ∧ b.indices 190345=a.indices 181220 ∧ b.memory=a.memory ∧ b.registers=a.registers ∧
      ∀ k,k∉[190470,190471,190472,190473,190345] → b.indices k=a.indices k:=by
  intro b;refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first | (intro k no;simp at no;simp [b,saveOuterLevel,run,applyAssignment,destination,value,Function.update_apply,no]) |
    simp [b,saveOuterLevel,run,applyAssignment,destination,value]

theorem finish_outer_level (a:MachineState) (pc:a.pc=0) (zero:a.indices 190473=0):
    ∃ f,execute finishOuterLevel 5 a=some f ∧ Halted finishOuterLevel f ∧
      f.indices 180012=a.indices 190470 ∧ f.indices 181220=a.indices 190471 ∧ f.indices 183048=a.indices 190472 ∧
      f.registers 190368=a.registers 190368*2 ∧ f.memory=a.memory ∧
      (∀ k,k∉[180012,181220,183048] → f.indices k=a.indices k) ∧ ∀ k,k≠190368 → f.registers k=a.registers k:=by
  obtain ⟨prep,hp,_⟩:=program_correct restoreOuterLevel a pc
  let b:={run restoreOuterLevel a with pc:=0}
  let f:={b with pc:=1,registers:=Function.update b.registers 190368 (b.registers 190368+b.registers 190368)}
  have ex:execute doubleGridRadix 1 b=some f:=by simp [doubleGridRadix,execute,step,b,f]
  have stop:Halted doubleGridRadix f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ prep hp ex,halted_sequence _ _ _ stop,?_,?_,?_,?_,run_memory _ _,?_,?_⟩
  · simp [f,b,restoreOuterLevel,run,relocateState,applyAssignment,destination,value,zero]
  · simp [f,b,restoreOuterLevel,run,relocateState,applyAssignment,destination,value,zero]
  · simp [f,b,restoreOuterLevel,run,relocateState,applyAssignment,destination,value,zero]
  · change Function.update b.registers 190368 _ 190368=_;rw [Function.update_self];change a.registers 190368+a.registers 190368=_;ring
  · intro k no;simp at no;simp [f,b,restoreOuterLevel,run,relocateState,applyAssignment,destination,value,Function.update_apply,no]
  · intro k no;simp [f,b,restoreOuterLevel,run,relocateState,applyAssignment,destination,value,Function.update_apply,no]
end NLARootBatch.MomentGeometry
end
