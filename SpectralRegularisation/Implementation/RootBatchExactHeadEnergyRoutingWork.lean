module

public import SpectralRegularisation.Implementation.RootBatchExactHeadEnergyRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode
def setupEnergy : List Assignment := [.literal 3 0,.add 187400 0 3,.add 187401 1 3,.add 187402 15 3,
 .add 187403 16 3,.literal 187404 0,.literal 187405 1]
def finishEnergy : List Assignment := [.add 31 187403 187400]
structure EnergyRegisters (a f:MachineState):Prop where
  count:f.indices 187400=a.indices 0
  width:f.indices 187401=a.indices 1
  input:f.indices 187402=a.indices 15
  dest:f.indices 187403=a.indices 16
  start:f.indices 187404=0
  one:f.indices 187405=1
theorem route_head_inputs (a:MachineState) (pc:a.pc=0):∃ b,
    execute (program setupEnergy) 7 a=some b ∧ Halted (program setupEnergy) b ∧
    b.memory=a.memory ∧ b.registers=a.registers ∧ EnergyRegisters a b ∧
    ∀ k,3<k → k<187400 ∨ 187405<k → b.indices k=a.indices k:=by
  let b:=run setupEnergy a
  obtain ⟨go,h,_⟩:=program_correct setupEnergy a pc
  refine ⟨b,go,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · constructor <;> simp [b,setupEnergy,run,applyAssignment,value,destination]
  · intro k hi out
    simp [b,setupEnergy,run,applyAssignment,value,destination,Function.update_of_ne (show k≠3 by omega),
      Function.update_of_ne (show k≠187400 by omega),Function.update_of_ne (show k≠187401 by omega),Function.update_of_ne (show k≠187402 by omega),
      Function.update_of_ne (show k≠187403 by omega),Function.update_of_ne (show k≠187404 by omega),Function.update_of_ne (show k≠187405 by omega)]
theorem publish_energy_front (a:MachineState) (pc:a.pc=0):∃ f,
    execute (program finishEnergy) 1 a=some f ∧ Halted (program finishEnergy) f ∧
    f.memory=a.memory ∧ f.indices 31=a.indices 187403+a.indices 187400 ∧ ∀ k,k≠31 → f.indices k=a.indices k:=by
  let f:=run finishEnergy a
  obtain ⟨go,h,_⟩:=program_correct finishEnergy a pc
  refine ⟨f,go,h,run_memory _ _,?_,?_⟩
  · simp [f,finishEnergy,run,applyAssignment,value,destination]
  · intro k ne;simp [f,finishEnergy,run,applyAssignment,value,destination,Function.update_of_ne ne]
end NLARootBatch.ExactHead
end
