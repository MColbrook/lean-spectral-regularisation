module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialFramesWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.FactoredPerturbation
def formCoordinates:=sequenceProgram coreProgram sourceAdjointProgram
theorem form_coordinates {n r l:ℕ} {D:SourceData n r l} (a:MachineState) (pc:a.pc=0) (data:OrdinarySource D a) :
    ∃ t f,execute formCoordinates t a=some f ∧ Halted formCoordinates f ∧
      t≤NLAGeneralRectangularProductProgram.clock n l r+NLALocalIterationLowAdjointProgram.clock n l+41 ∧
      f.indices 31=adjointEnd (a.indices 31+2*n*l) n l ∧ OrdinarySource D f ∧
      StoredMatrix (D.Q*D.F) 184205 f ∧ StoredMatrix D.Sᴴ 184103 f ∧
      (∀ z, z < a.indices 31 → f.memory z=a.memory z) ∧
      (∀ i, guardedTrialIndex i=true → f.indices i=a.indices i) ∧
      ∀ (i : ℕ), 90000 ≤ i → f.registers i=a.registers i := by
  obtain ⟨u,b,ex,hb,cost,ptr,top,prod,mem,idx⟩:=compute_core a pc data.dim data.rightRank data.leftRank data.q.live data.core.live
  have frame:=original_trial_frames false ex
  have up:a.indices 31≤b.indices 31:=by omega
  let c:MachineState:={b with pc:=0}
  have keep:∀ i∈[180000,181210,181211,120001,120002,120003,181212,187173,181213],c.indices i=a.indices i:=by
    intro i h;apply frame.1 i;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>decide
  have mid:OrdinarySource D c:=data.transfer keep up mem
  have qf:StoredMatrix (D.Q*D.F) 184205 c:=by
    constructor
    · change b.indices 184205+2*n*l≤b.indices 31;rw [ptr,top]
    · change rawMatrix b.memory (b.indices 184205) n l=_;rw [ptr,prod,data.q.words,data.core.words]
  have source:=mid.source.live
  rw [Nat.mul_assoc] at source
  obtain ⟨v,f,run,hf,time,out,front,adj,old,nat⟩:=compute_source_adjoint c rfl mid.dim mid.leftRank source
  have guard:=original_trial_frames true run
  have grow:c.indices 31≤f.indices 31:=by rw [front];unfold adjointEnd adjointDest;omega
  have same:∀ i∈[180000,181210,181211,120001,120002,120003,181212,187173,181213],f.indices i=c.indices i:=by
    intro i h;apply guard.1 i;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>decide
  have dat:=mid.transfer same grow old
  have liveQ:=stored_matrix_transfer qf (nat _ (by decide) (by decide) (by decide)) grow old
  have liveS:StoredMatrix D.Sᴴ 184103 f:=by
    constructor
    · rw [out,front];unfold adjointEnd;rw [Nat.mul_right_comm 2 l n]
    · rw [adj,mid.source.words]
  let final:=relocateState coreProgram.length f
  refine ⟨_,final,execute_sequence _ _ _ _ _ _ _ ex hb run,halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change f.indices 31=_;change f.indices 31=adjointEnd (b.indices 31) n l at front;rw [front,top]
  · exact dat.transfer (fun i _=>rfl) le_rfl (fun z _=>rfl)
  · exact stored_matrix_transfer liveQ rfl le_rfl (fun z _=>rfl)
  · exact stored_matrix_transfer liveS rfl le_rfl (fun z _=>rfl)
  · intro z hz;exact (old z (hz.trans_le up)).trans (mem z hz)
  · intro i h;exact (guard.1 i h).trans (frame.1 i h)
  · intro i h;exact (guard.2 i h).trans (frame.2 i h)
end NLARootBatch.ActualTrial
end
