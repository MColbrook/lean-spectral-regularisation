module

public import SpectralRegularisation.Implementation.RootBatchFreshRootsAndOriginalMemoryWork
public import SpectralRegularisation.Implementation.RootBatchActualFastCofactorProducerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def saveFactorPort:List Assignment:=[.literal 4 0,.add 187610 17 4]
def restoreQueryPorts:List Assignment:=[.literal 4 0,.add 17 187610 4,.add 113707 96081 4]
theorem save_factor_port (a:MachineState)(pc:a.pc=0):let f:=run saveFactorPort a
    execute (program saveFactorPort) 2 a=some f ∧ Halted (program saveFactorPort) f ∧ f.indices 187610=a.indices 17 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀k,k≠4 → k≠187610 → f.indices k=a.indices k:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct saveFactorPort a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,saveFactorPort,run,applyAssignment,value,destination]
  · intro k h1 h2;simp [f,saveFactorPort,run,applyAssignment,value,destination,Function.update_of_ne h1,Function.update_of_ne h2]
theorem restore_query_ports (a:MachineState)(pc:a.pc=0):let f:=run restoreQueryPorts a
    execute (program restoreQueryPorts) 3 a=some f ∧ Halted (program restoreQueryPorts) f ∧ f.indices 17=a.indices 187610 ∧
      f.indices 113707=a.indices 96081 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧ ∀k,k≠4 → k≠17 → k≠113707 → f.indices k=a.indices k:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct restoreQueryPorts a pc
  refine ⟨ex,hh,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,restoreQueryPorts,run,applyAssignment,value,destination]
  · simp [f,restoreQueryPorts,run,applyAssignment,value,destination]
  · intro k h1 h2 h3;simp [f,restoreQueryPorts,run,applyAssignment,value,destination,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
end NLARootBatch.Log.Pack
end
