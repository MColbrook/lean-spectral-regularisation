module

public import SpectralRegularisation.Implementation.RootBatchExactAllocatorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

theorem allocated_target_layout (a : MachineState) :
    (allocatedTarget a).indices 133000=0 ∧ (allocatedTarget a).indices 133003=1 ∧
    (allocatedTarget a).indices 133012=a.indices 0 ∧ (allocatedTarget a).indices 132797=a.indices 31 ∧
    (allocatedTarget a).indices 133011=a.indices 31+2*a.indices 0 ∧
    (allocatedTarget a).indices 133002=a.indices 133002 ∧ (allocatedTarget a).indices 143000=a.indices 143000 :=by
  simp [allocatedTarget,zeroPrefixState,allocationInput,allocateSumArgs,run,applyAssignment,destination,value,Nat.mul_comm]

theorem allocated_target_zero (a : MachineState) (i : ℕ) (hi : i<a.indices 0) :
    complexWord (allocatedTarget a).memory ((allocatedTarget a).indices 132797+2*i)=0 :=by
  have hp:=(allocated_target_layout a).2.2.2.1
  rw [hp];apply Complex.ext
  · exact memoryBlockWrite_inside (allocationInput a).memory (a.indices 31) (2*a.indices 0) (fun _=>0) (2*i) (by omega)
  · simp only [complexWord,allocatedTarget,zeroPrefixState,Complex.zero_im,Nat.add_assoc]
    exact memoryBlockWrite_inside (allocationInput a).memory (a.indices 31) (2*a.indices 0) (fun _=>0) (2*i+1) (by omega)

theorem allocated_target_prefix (a : MachineState) (x : ℕ) (hx : x<a.indices 31) :
    (allocatedTarget a).memory x=a.memory x:=by
  simp only [allocatedTarget,zeroPrefixState]
  rw [memoryBlockWrite_outside (allocationInput a).memory (a.indices 31) (2*a.indices 0) (fun _=>0) x (Or.inl hx)]
  exact congrFun (run_memory allocateSumArgs a) x
end NLARootBatch.Packed
end
