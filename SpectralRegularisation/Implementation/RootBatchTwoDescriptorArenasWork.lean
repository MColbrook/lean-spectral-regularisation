module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def allocateTwoDescriptorArenas : List Assignment := [
  .literal 183042 0,.literal 183043 21,.mul 183044 180012 183043,
  .add 183040 31 183042,.add 183041 183040 183044,.add 31 183041 183044]
def descriptorArenaPort (left : Bool) : ℕ := if left then 183041 else 183040
def selectDescriptorRecord (left : Bool) : List Assignment := [
  .literal 183042 0,.literal 183043 21,.mul 183044 181220 183043,
  .add 133005 (descriptorArenaPort left) 183044]

theorem allocate_two_descriptor_arenas (a : MachineState) (pc : a.pc = 0) :
    execute (program allocateTwoDescriptorArenas) 6 a = some (run allocateTwoDescriptorArenas a) ∧
    Halted (program allocateTwoDescriptorArenas) (run allocateTwoDescriptorArenas a) ∧
    (run allocateTwoDescriptorArenas a).indices 183040 = a.indices 31 ∧
    (run allocateTwoDescriptorArenas a).indices 183041 = a.indices 31+21*a.indices 180012 ∧
    (run allocateTwoDescriptorArenas a).indices 31 = a.indices 31+42*a.indices 180012 ∧
    (run allocateTwoDescriptorArenas a).memory = a.memory ∧
    (run allocateTwoDescriptorArenas a).registers = a.registers ∧
    (∀ k, k ∉ allocateTwoDescriptorArenas.map destination →
      (run allocateTwoDescriptorArenas a).indices k = a.indices k) := by
  obtain ⟨go,halt,_⟩ := program_correct allocateTwoDescriptorArenas a pc
  refine ⟨go,halt,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [run,allocateTwoDescriptorArenas,applyAssignment,destination,value]
  · simp [run,allocateTwoDescriptorArenas,applyAssignment,destination,value,Nat.mul_comm]
  · simp [run,allocateTwoDescriptorArenas,applyAssignment,destination,value]; omega
  · intro k outside
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)

theorem select_descriptor_record (left : Bool) (a : MachineState) (pc : a.pc = 0) :
    execute (program (selectDescriptorRecord left)) 4 a = some (run (selectDescriptorRecord left) a) ∧
    Halted (program (selectDescriptorRecord left)) (run (selectDescriptorRecord left) a) ∧
    (run (selectDescriptorRecord left) a).indices 133005 =
      a.indices (descriptorArenaPort left)+21*a.indices 181220 ∧
    (run (selectDescriptorRecord left) a).memory = a.memory ∧
    (run (selectDescriptorRecord left) a).registers = a.registers ∧
    (∀ k, k ∉ (selectDescriptorRecord left).map destination →
      (run (selectDescriptorRecord left) a).indices k = a.indices k) := by
  obtain ⟨go,halt,_⟩ := program_correct (selectDescriptorRecord left) a pc
  refine ⟨go,halt,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases left <;> simp [run,selectDescriptorRecord,descriptorArenaPort,applyAssignment,destination,value,Nat.mul_comm]
  · intro k outside
    apply run_index_outside
    intro q member eq
    exact outside (List.mem_map.mpr ⟨q,member,eq.symm⟩)

end NLARootBatch.TriangularPreparation
end
