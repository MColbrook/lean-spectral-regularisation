module

public import SpectralRegularisation.Implementation.RootBatchActualOrdinalLaneNextWork
public import SpectralRegularisation.Implementation.RootBatchQRSignGatherAllRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open NLARootBatch.Gather DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate NLALocalIterationMixedMomentLoopCode
open scoped Matrix.Norms.L2Operator
theorem normalized_original_target_lane {n r s m h B:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {lab:ℕ→Fin n}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (H:D.H≤(2:ℝ)^h) (side:Bool) (a:MachineState) (pc:a.pc=0)
    (src:TargetLaneInputs D z pick (fun i:Fin m=>lab i.val) side h B a) (start:a.indices 143010=0)
    (count:a.indices 177004=m) (unit:a.indices 184211=1):
    let w:=if side then s else r
    ∃ t f,execute (normalizedTargetLane side) t a=some f ∧ Halted (normalizedTargetLane side) f ∧
      t≤m*ordinalBill n w h+1 ∧ f.indices 143010=m ∧ OrdinalLaneProgress D z pick lab side a f m:=by
  intro w
  have body (i:ℕ) (b:MachineState) (lt:i<m) (_:b.pc=0) (ix:b.indices 143010=i)
      (cap:b.indices 177004=m) (one:b.indices 184211=1) (progress:OrdinalLaneProgress D z pick lab side a b i):=
    normalize_next_original_ordinal near H src lt ix cap one progress
  obtain ⟨t,f,go,stop,idx,_,_,progress,cost⟩:=counted_by_cost (normalizedTargetLane side) 143010 177004 184211
    0 1 ((normalizedOrdinal side).length+1) m (fun i=>i*ordinalBill n w h)
    (by decide) (by decide) (guard_at ..) (fun j b=>OrdinalLaneProgress D z pick lab side a b j)
    body m 0 a (by omega) pc start count unit (OrdinalLaneProgress.initial lab side a)
  exact ⟨t,f,go,code_halted _ _ _ _ _ stop,by simpa using cost,idx,⟨progress.ports,progress.outside,progress.rows⟩⟩
end NLARootBatch.Packed
end
