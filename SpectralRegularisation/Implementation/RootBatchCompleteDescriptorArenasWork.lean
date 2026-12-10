module

public import SpectralRegularisation.Implementation.RootBatchTwoDescriptorArenasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

/-- Each side also has the existing final-Q query record after its occupied
group records. Reserve that record as well as all genuine group records. -/
def allocateTwoCompleteDescriptorArenas : List Assignment := [
  .literal 183042 0,.literal 183047 1,.add 183046 180012 183047,
  .literal 183043 21,.mul 183044 183046 183043,
  .add 183040 31 183042,.add 183041 183040 183044,.add 31 183041 183044]

theorem allocate_two_complete_descriptor_arenas (a : MachineState) (pc : a.pc = 0) :
    execute (program allocateTwoCompleteDescriptorArenas) 8 a = some (run allocateTwoCompleteDescriptorArenas a) ∧
    Halted (program allocateTwoCompleteDescriptorArenas) (run allocateTwoCompleteDescriptorArenas a) ∧
    (run allocateTwoCompleteDescriptorArenas a).indices 183040 = a.indices 31 ∧
    (run allocateTwoCompleteDescriptorArenas a).indices 183041 = a.indices 31+21*(a.indices 180012+1) ∧
    (run allocateTwoCompleteDescriptorArenas a).indices 31 = a.indices 31+42*(a.indices 180012+1) ∧
    (run allocateTwoCompleteDescriptorArenas a).memory = a.memory ∧
    (run allocateTwoCompleteDescriptorArenas a).registers = a.registers ∧
    (∀ k, k ∉ allocateTwoCompleteDescriptorArenas.map destination →
      (run allocateTwoCompleteDescriptorArenas a).indices k = a.indices k) := by
  obtain ⟨go,halt,_⟩ := program_correct allocateTwoCompleteDescriptorArenas a pc
  refine ⟨go,halt,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [run,allocateTwoCompleteDescriptorArenas,applyAssignment,destination,value]
  · simp [run,allocateTwoCompleteDescriptorArenas,applyAssignment,destination,value,Nat.mul_comm]
  · simp [run,allocateTwoCompleteDescriptorArenas,applyAssignment,destination,value]; omega
  · intro k outside
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)

end NLARootBatch.TriangularPreparation
end
