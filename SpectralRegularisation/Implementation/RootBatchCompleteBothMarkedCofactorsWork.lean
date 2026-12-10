module

public import SpectralRegularisation.Implementation.RootBatchCompleteMarkedCofactorLaneWork
public import SpectralRegularisation.Implementation.RootBatchIndependentMarkedTargetRangesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def resetMarkedOrdinal:List Assignment:=[.literal 143010 0]
def bothOriginalCofactorLanes:=sequenceProgram (normalizedTargetLane false) (sequenceProgram (program resetMarkedOrdinal) (normalizedTargetLane true))
theorem both_original_cofactor_lanes {n r s m h B:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {lab:ℕ→Fin n}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (H:D.H≤(2:ℝ)^h) (a:MachineState) (pc:a.pc=0)
    (src:∀ b:Bool,TargetLaneInputs D z pick (fun i:Fin m=>lab i.val) b h B a)
    (ranges:IndependentTargetRanges a m r s) (start:a.indices 143010=0) (count:a.indices 177004=m) (unit:a.indices 184211=1):
    ∃ t f,execute bothOriginalCofactorLanes t a=some f ∧ Halted bothOriginalCofactorLanes f ∧
      t≤m*ordinalBill n r h+m*ordinalBill n s h+5 ∧ f.indices 143010=m ∧
      (∀ side:Bool,TargetRowsDone f.memory (a.indices (sourcePort side 177018)) (a.indices (savedScalePort side)) (if side then s else r) m
        (fun j=>originalScaleOK D z pick side (lab j)) (fun j=>originalOutputWord D z pick side (lab j))) ∧
      (∀ x,x<B → f.memory x=a.memory x) ∧
      ∀ k,k∈targetProtectedPorts → k≠143010 → k≠184200 → f.indices k=a.indices k:=by
  obtain ⟨u,b,ex,hb,bt,_,right⟩:=normalized_original_target_lane near H false a pc (src false) start count unit
  let b0:={b with pc:=0}
  obtain ⟨reset,hr,_⟩:=program_correct resetMarkedOrdinal b0 rfl
  let c:={run resetMarkedOrdinal b0 with pc:=0}
  have cm:c.memory=b.memory:=run_memory _ _
  have index (k:ℕ) (ne:k≠143010):c.indices k=b.indices k:=by simp [c,b0,resetMarkedOrdinal,run,applyAssignment,value,destination,Function.update_of_ne ne]
  have co (k:ℕ) (hk:k∈targetProtectedPorts) (n0:k≠143010) (n1:k≠184200):c.indices k=a.indices k:=(index _ n0).trans (right.ports _ hk n0 n1)
  have lowR (x:ℕ) (hx:x<B):c.memory x=a.memory x:=by
    have l:=(src false).layout;have g:=l.guard;have bb:=l.afterRows;have sc:=l.afterScales
    exact (congrFun cm x).trans (right.outside x (by omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩)
  have leftData:TargetLaneInputs D z pick (fun i:Fin m=>lab i.val) true h B c:=(src true).transport co lowR
  have zero:c.indices 143010=0:=by simp [c,resetMarkedOrdinal,run,applyAssignment,value,destination]
  obtain ⟨v,f,go,hf,ct,rank,left⟩:=normalized_original_target_lane near H true c rfl leftData zero
    ((co _ (by decide) (by decide) (by decide)).trans count) ((co _ (by decide) (by decide) (by decide)).trans unit)
  have lbase:c.indices 177019=a.indices 177019:=co _ (by decide) (by decide) (by decide)
  have lscale:c.indices 184210=a.indices 184210:=co _ (by decide) (by decide) (by decide)
  have cap:c.indices 125=a.indices 125:=co _ (by decide) (by decide) (by decide)
  have kept (x:ℕ) (hx:x<a.indices 125) (out:OutsideTargetRows (a.indices 177019) (a.indices 184210) s m x):f.memory x=b.memory x:=by
    apply Eq.trans _ (congrFun cm x);apply left.outside x (cap.symm ▸ hx)
    change OutsideTargetRows (c.indices 177019) (c.indices 184210) s m x;rw [lbase,lscale];exact out
  have rr:=right_rows_survive_left ranges right.rows kept
  have lr:=left.rows
  change TargetRowsDone f.memory (c.indices 177019) (c.indices 184210) s m _ _ at lr
  rw [lbase,lscale] at lr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb (execute_sequence _ _ _ _ _ _ _ reset hr go),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,rank,?_,?_,?_⟩
  · change u+1+(1+1+v)≤_;change u≤m*ordinalBill n r h+1 at bt;change v≤m*ordinalBill n s h+1 at ct;omega
  · intro side;cases side <;> first | exact rr | exact lr
  · intro x hx
    have l:=(src true).layout;have g:=l.guard;have bb:=l.afterRows;have sc:=l.afterScales
    change B+2*n≤a.indices 177019 at g
    change a.indices 177019+2*(m*s)≤a.indices 184210 at bb
    change a.indices 184210+m≤a.indices 125 at sc
    exact (kept x (by omega) ⟨Or.inl (by omega),Or.inl (by omega)⟩).trans ((congrFun cm x).symm.trans (lowR x hx))
  · intro k hk n0 n1;exact (left.ports k hk n0 n1).trans (co k hk n0 n1)
end NLARootBatch.Packed
end
