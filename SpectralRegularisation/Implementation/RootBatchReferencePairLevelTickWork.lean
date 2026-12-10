module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitFinePairScheduleWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.MomentConstruction NLARootBatch.Packed

def pairLevelAdvance:List Assignment:=[.literal 190575 0,.literal 191512 1,.add 190345 190345 191512,.add 191510 191510 191512]
def pairLevelTick:=sequenceProgram (program pairLevelAdvance) doubleSpatialRadix
def pairLevelState (a:MachineState):MachineState:=
  let g:=run pairLevelAdvance {a with pc:=0}
  relocateState (program pairLevelAdvance).length {g with pc:=1,registers:=Function.update g.registers 190368 (g.registers 190368+g.registers 190368)}
def fineLevelBody:=sequenceProgram emitFinePairs pairLevelTick
def fineLevelSweep:=Scan.code 191510 191511 fineLevelBody

theorem pair_level_tick (a:MachineState):
    let f:=pairLevelState a
    execute pairLevelTick 6 {a with pc:=0}=some f ∧ Halted pairLevelTick f ∧ f.indices 190575=0 ∧
      f.indices 190345=a.indices 190345+1 ∧ f.indices 191510=a.indices 191510+1 ∧ f.registers 190368=2*a.registers 190368 ∧
      f.memory=a.memory ∧ (∀ q,q∉[190575,191512,190345,191510] → f.indices q=a.indices q) ∧
      ∀ q,q≠190368 → f.registers q=a.registers q:=by
  intro f
  let g:=run pairLevelAdvance {a with pc:=0}
  obtain ⟨prep,hp,_⟩:=program_correct pairLevelAdvance {a with pc:=0} rfl
  have tick:execute doubleSpatialRadix 1 {g with pc:=0}=some {g with pc:=1,registers:=Function.update g.registers 190368 (g.registers 190368+g.registers 190368)}:=by simp [doubleSpatialRadix,execute,step]
  have stop:Halted doubleSpatialRadix {g with pc:=1,registers:=Function.update g.registers 190368 (g.registers 190368+g.registers 190368)}:=rfl
  refine ⟨execute_sequence _ _ _ _ _ _ _ prep hp tick,halted_sequence _ _ _ stop,?_,?_,?_,?_,run_memory _ _,?_,?_⟩
  · simp [f,pairLevelState,relocateState,pairLevelAdvance,run,applyAssignment,destination,value]
  · simp [f,pairLevelState,relocateState,pairLevelAdvance,run,applyAssignment,destination,value]
  · simp [f,pairLevelState,relocateState,pairLevelAdvance,run,applyAssignment,destination,value]
  · simp [f,pairLevelState,relocateState,run_reals,two_mul]
  · intro q safe;simp at safe;simp [f,pairLevelState,relocateState,pairLevelAdvance,run,applyAssignment,destination,value,Function.update_apply,safe]
  · intro q ne;simp [f,pairLevelState,relocateState,Function.update_of_ne ne,run_reals]
end NLARootBatch.MomentGeometry
end
