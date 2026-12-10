module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinDescriptorFieldsWork
public import SpectralRegularisation.Implementation.RootBatchDyadicGroupPortsWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork
public import SpectralRegularisation.Implementation.RootBatchTwoDescriptorArenasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.TriangularPreparation

abbrev descriptorBasePort := descriptorArenaPort
def descriptorPointer (left : Bool) (a : MachineState) := a.indices (descriptorBasePort left)+21*a.indices 181220
def bindThinDescriptor (left : Bool) : List Assignment := selectDescriptorRecord left ++ [
  .add 132700 132853 183042,.add 132707 132870 183042,.add 132708 132871 183042,
  .add 132709 132872 183042,.add 132710 132873 183042]
structure ThinDescriptorPorts (left : Bool) (a f : MachineState) : Prop where
  pointer : f.indices 133005=descriptorPointer left a
  rank : f.indices 132700=a.indices 132853
  col : ∀ p,f.indices (columnPort p)=a.indices (planeColumn p)
  bias : ∀ p,f.indices (biasPort p)=a.indices (planeBias p)
  indices : ∀ k,k∉[183042,183043,183044,133005,132700,132707,132708,132709,132710] → f.indices k=a.indices k
  reals : f.registers=a.registers
  memory : f.memory=a.memory

theorem bind_thin_descriptor (left : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (program (bindThinDescriptor left)) 9 a=some f ∧ Halted (program (bindThinDescriptor left)) f ∧
      ThinDescriptorPorts left a f := by
  obtain ⟨e,h,_⟩:=program_correct (bindThinDescriptor left) a pc
  refine ⟨_,e,h,⟨?_,?_,?_,?_,?_,run_reals _ _,run_memory _ _⟩⟩
  · cases left <;> simp [descriptorPointer,descriptorBasePort,descriptorArenaPort,selectDescriptorRecord,Nat.mul_comm,bindThinDescriptor,run,applyAssignment,destination,value]
  · cases left <;> simp [descriptorBasePort,descriptorArenaPort,selectDescriptorRecord,Nat.mul_comm,bindThinDescriptor,run,applyAssignment,destination,value]
  · intro p;cases p <;> cases left <;> simp [columnPort,planeColumn,descriptorBasePort,descriptorArenaPort,selectDescriptorRecord,Nat.mul_comm,bindThinDescriptor,run,applyAssignment,destination,value]
  · intro p;cases p <;> cases left <;> simp [biasPort,planeBias,descriptorBasePort,descriptorArenaPort,selectDescriptorRecord,Nat.mul_comm,bindThinDescriptor,run,applyAssignment,destination,value]
  · intro k hk;apply run_index_outside;intro x hx eq;apply hk
    have member:=List.mem_map.mpr ⟨x,hx,eq.symm⟩
    simpa [bindThinDescriptor,selectDescriptorRecord,destination,List.mem_cons,List.not_mem_nil,or_false] using member
end NLARootBatch.ReferenceTransport
end
