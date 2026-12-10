module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork
public import SpectralRegularisation.Implementation.RootBatchReferencePriceSpatialStrideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMaterializeSpatialLevelsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStoredSuffixPathsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def spatialControlSetup:List Assignment:=[.literal 190521 0,.literal 190345 0,.literal 190529 1,.add 190524 190302 190529]
def resetLevelPower:Program:=[.literal 190368 1 1,.halt]
def startSpatialSweep:=sequenceProgram (program spatialControlSetup) resetLevelPower

theorem start_spatial_sweep (a:MachineState)(pc:a.pc=0):
    ∃ f,execute startSpatialSweep 6 a=some f ∧ Halted startSpatialSweep f ∧
      f.indices 190521=0 ∧ f.indices 190345=0 ∧ f.indices 190524=a.indices 190302+1 ∧ f.registers 190368=1 ∧
      f.memory=a.memory ∧ (∀i,i∉[190521,190345,190529,190524] → f.indices i=a.indices i) ∧
      ∀i,i≠190368 → f.registers i=a.registers i:=by
  let b:=run spatialControlSetup a
  let f:MachineState:={b with pc:=1,registers:=Function.update b.registers 190368 1}
  obtain ⟨go,hb,_⟩:=program_correct spatialControlSetup a pc
  have endp:execute resetLevelPower 1 {b with pc:=0}=some f:=by simp [resetLevelPower,execute,step,f]
  have hh:Halted resetLevelPower f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ go hb endp,halted_sequence _ _ _ hh,?_,?_,?_,?_,run_memory _ _,?_,?_⟩
  · change b.indices 190521=0;simp [b,spatialControlSetup,run,applyAssignment,destination,value]
  · change b.indices 190345=0;simp [b,spatialControlSetup,run,applyAssignment,destination,value]
  · change b.indices 190524=_;simp [b,spatialControlSetup,run,applyAssignment,destination,value]
  · change Function.update b.registers (190368:ℕ) (1:ℝ) 190368=1;simp
  · intro i hi;change b.indices i=a.indices i;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp [b,spatialControlSetup,run,applyAssignment,destination,value,Function.update_apply,hi]
  · intro i hi;change Function.update b.registers 190368 1 i=_;rw [Function.update_of_ne hi];exact congrFun (run_reals _ _) _
def spatialSourcePorts:List ℕ:=[180000,185150,187460,187461,187462,187463,190302,190520,190522,190523]
theorem path_source_controls {s f:MachineState}{t:ℕ}(ex:execute sourceSpatialPaths t s=some f):
    ∀i∈spatialSourcePorts,f.indices i=s.indices i:=by
  have ok:avoidsIndexSet sourceSpatialPaths spatialSourcePorts.contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ ok ex (by simpa using hi)
theorem level_source_controls {s f:MachineState}{t:ℕ}(ex:execute materializeSpatialLevels t s=some f):
    ∀i∈spatialSourcePorts,f.indices i=s.indices i:=by
  have ok:avoidsIndexSet materializeSpatialLevels spatialSourcePorts.contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ ok ex (by simpa using hi)
end NLARootBatch.MomentConstruction
end
