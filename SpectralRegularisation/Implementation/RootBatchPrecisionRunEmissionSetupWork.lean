module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def runEmissionSetup : List Assignment := [
  .sub 180011 180000 180010,.literal 180007 5,
  .mul 133005 180012 180007,.add 133005 180013 133005]
def negateRunKey : Program := [.literal 180004 (-1) 1,.mul 180004 180004 180000 2,.halt]
def prepareRunEmission := sequenceProgram (program runEmissionSetup) negateRunKey

theorem prepare_run_emission (a : MachineState) (pc : a.pc = 0) :
    ∃ f, execute prepareRunEmission 7 a = some f ∧ Halted prepareRunEmission f ∧ f.memory = a.memory ∧
      f.indices 180011 = a.indices 180000-a.indices 180010 ∧
      f.indices 133005 = a.indices 180013+5*a.indices 180012 ∧ f.registers 180004 = -a.registers 180000 ∧
      (∀ k, k ≠ 180011 → k ≠ 180007 → k ≠ 133005 → f.indices k = a.indices k) ∧
      (∀ k, k ≠ 180004 → f.registers k = a.registers k) := by
  obtain ⟨first,halt,_⟩ := program_correct runEmissionSetup a pc
  let c := {run runEmissionSetup a with pc := 0}
  let d := {c with pc := 2, registers := Function.update c.registers 180004 (-c.registers 180000)}
  have second : execute negateRunKey 2 c = some d := by simp [execute,step,negateRunKey,c,d]
  have stop : Halted negateRunKey d := rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first halt second,halted_sequence _ _ _ stop,?_,?_,?_,?_,?_,?_⟩
  · change d.memory = a.memory
    exact run_memory runEmissionSetup a
  · simp [relocateState,d,c,run,runEmissionSetup,applyAssignment,destination,value]
  · simp [relocateState,d,c,run,runEmissionSetup,applyAssignment,destination,value,Nat.mul_comm]
  · change (Function.update c.registers 180004 (-c.registers 180000)) 180004 = _
    simp only [Function.update_self,show c.registers = a.registers from run_reals _ _]
  · intro k nw nf na
    simp [relocateState,d,c,run,runEmissionSetup,applyAssignment,destination,value,
      Function.update_of_ne nw,Function.update_of_ne nf,Function.update_of_ne na]
  · intro k nk
    change (Function.update c.registers 180004 (-c.registers 180000)) k = _
    rw [Function.update_of_ne nk]
    exact congrFun (run_reals runEmissionSetup a) k

end NLARootBatch.PrecisionGroups
end
