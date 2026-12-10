module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def spatialPrecisionIndices:List Assignment:=[.literal 190529 26,.mul 132702 190529 187463]
def spatialPrecisionReals:Program:=[.copy 132730 187464 1,.copy 132731 187465 2,.copy 132732 187466 3,.halt]
def spatialPrecisionState (a:MachineState):MachineState:=
  {a with pc:=3,registers:=Function.update (Function.update (Function.update a.registers 132730 (a.registers 187464))
    132731 (a.registers 187465)) 132732 (a.registers 187466)}
def reloadSpatialPrecision:=sequenceProgram (program spatialPrecisionIndices) spatialPrecisionReals
theorem reload_spatial_precision (a:MachineState)(pc:a.pc=0):
    ∃ f,execute reloadSpatialPrecision 6 a=some f ∧ Halted reloadSpatialPrecision f ∧
    f.indices 132702=26*a.indices 187463 ∧ f.registers 132730=a.registers 187464 ∧
    f.registers 132731=a.registers 187465 ∧ f.registers 132732=a.registers 187466 ∧ f.memory=a.memory ∧
    (∀ i,i≠190529 → i≠132702 → f.indices i=a.indices i) ∧ (∀ i,i∉[132730,132731,132732] → f.registers i=a.registers i):=by
  obtain ⟨go,hh,_⟩:=program_correct spatialPrecisionIndices a pc
  let a0:MachineState:={run spatialPrecisionIndices a with pc:=0}
  have copy:execute spatialPrecisionReals 3 a0=some (spatialPrecisionState a0):=by
    simp [a0,spatialPrecisionReals,spatialPrecisionState,execute,step]
  have h:Halted spatialPrecisionReals (spatialPrecisionState a0):=rfl
  let f:=relocateState (program spatialPrecisionIndices).length (spatialPrecisionState a0)
  have regs(i:ℕ):a0.registers i=a.registers i:=congrFun (run_reals spatialPrecisionIndices a) i
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ go hh copy,halted_sequence _ _ _ h,?_,?_,?_,?_,run_memory _ _,?_,?_⟩
  · simp [f,relocateState,a0,spatialPrecisionState,spatialPrecisionIndices,run,applyAssignment,destination,value]
  · simp [f,relocateState,spatialPrecisionState,regs]
  · simp [f,relocateState,spatialPrecisionState,regs]
  · simp [f,relocateState,spatialPrecisionState,regs]
  · intro i h0 h1;change (run spatialPrecisionIndices a).indices i=a.indices i
    simp [spatialPrecisionIndices,run,applyAssignment,destination,value,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro i hi;obtain ⟨h1,h2,h3⟩:(i≠132730 ∧ i≠132731 ∧ i≠132732):=by simpa using hi
    simp [f,relocateState,spatialPrecisionState,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,regs]
end NLARootBatch.MomentConstruction
end
