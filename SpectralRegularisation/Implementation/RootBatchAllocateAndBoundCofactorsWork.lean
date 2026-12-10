module

public import SpectralRegularisation.Implementation.RootBatchAllocatedCofactorPortTransferWork
public import SpectralRegularisation.Implementation.RootBatchOriginalTargetEnvelopeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def allocateAndBoundTargets:=sequenceProgram (program compactTargetArgs) (program targetEnvelopeArgs)
theorem allocate_and_bound_targets (a:MachineState) (pc:a.pc=0):
    ∃ f,execute allocateAndBoundTargets 35 a=some f ∧ Halted allocateAndBoundTargets f ∧ CompactTargetAllocation a f ∧
      f.indices 140=targetEnvelope (a.indices 177003) (a.indices 91010)*(8*a.indices 177003)+2 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k∈[91010,107700,113711,113712,177003,181210,181211,184207,184208] → f.indices k=a.indices k:=by
  obtain ⟨ex,hx,data,m0,r0⟩:=allocate_independent_target_panels a pc
  let b:={run compactTargetArgs a with pc:=0}
  obtain ⟨go,hg,_,exp,_,m1,r1⟩:=prepare_target_envelope b rfl
  let f:=run targetEnvelopeArgs b
  have saved (k:ℕ) (hk:k<184250) (ne:k≠140):f.indices k=b.indices k:=by
    simp only [f,targetEnvelopeArgs,run,applyAssignment,value,destination];repeat rw [Function.update_of_ne (by omega)]
  have stable (k:ℕ) (hk:k∈[91010,107700,113711,113712,177003,181210,181211,184207,184208]):b.indices k=a.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    simp only [b,compactTargetArgs,run,applyAssignment,value,destination];repeat rw [Function.update_of_ne (by omega)]
  have combined:=execute_sequence _ _ _ _ _ _ _ ex hx go
  refine ⟨_,combined,halted_sequence _ _ _ hg,?_,?_,m1.trans m0,r1.trans r0,?_⟩
  · apply data.transport
    intro k hk
    have b0:k<184250:=by simp only [allocatedHeaderPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega
    have b1:k≠140:=by simp only [allocatedHeaderPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega
    exact saved k b0 b1
  · have xp:f.indices 140=targetEnvelope (b.indices 177003) (b.indices 91010)*(8*b.indices 177003)+2:=exp
    rw [stable 177003 (by decide),stable 91010 (by decide)] at xp
    exact xp
  · intro k hk;have low:k<184250:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;omega
    have ne:k≠140:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;omega
    exact (saved _ low ne).trans (stable _ hk)
end NLARootBatch.Packed
end
