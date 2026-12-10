module

public import SpectralRegularisation.Implementation.RootBatchOrdinalLaneProgressWork
public import SpectralRegularisation.Implementation.RootBatchNormalizeActualOrdinalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate NLALocalIterationMixedMomentLoopCode
open scoped Matrix.Norms.L2Operator
def normalizedTargetLane (side:Bool):=code 143010 177004 184211 (normalizedOrdinal side)
def ordinalBill (n w h:ℕ):ℕ:=11*Nat.clog 2 (n+1)+56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+178
theorem normalize_next_original_ordinal {n r l m h B j:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {lab:ℕ→Fin n}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (H:D.H≤(2:ℝ)^h) {side:Bool} {a s:MachineState}
    (src:TargetLaneInputs D z pick (fun i:Fin m=>lab i.val) side h B a)
    (lt:j<m) (ix:s.indices 143010=j) (ct:s.indices 177004=m) (unit:s.indices 184211=1) (cur:OrdinalLaneProgress D z pick lab side a s j):
    let w:=if side then l else r
    ∃ t f,execute (normalizedTargetLane side) t {s with pc:=1}=some f ∧
      j*ordinalBill n w h+t+2≤(j+1)*ordinalBill n w h ∧ (normalizedTargetLane side)[f.pc]?=some (.indexAdd 143010 143010 184211 0) ∧
      f.indices 143010=j ∧ f.indices 177004=m ∧ f.indices 184211=1 ∧
      OrdinalLaneProgress D z pick lab side a (countedLoopBump f 143010 184211 0) (j+1):=by
  intro w
  let c:={s with pc:=0}
  have cur0:OrdinalLaneProgress D z pick lab side a c j:=⟨cur.ports,cur.outside,cur.rows⟩
  obtain ⟨u,g,P,go,hg,bill,sc,bin,pos,norm,bnd,words,frame,ports⟩:=
    normalize_actual_ordinal near H side ⟨j,lt⟩ c rfl ix (cur0.input src)
  obtain ⟨run,stop⟩:=kernel_execute 143010 177004 184211 (normalizedOrdinal side) {s with pc:=1} g rfl u go hg
  let base:=a.indices (sourcePort side 177018)
  let scales:=a.indices (savedScalePort side)
  have db:panelRowAddress c side w=ordinalRow base w j:=by
    unfold panelRowAddress ordinalRow base
    rw [cur0.ports _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide),show c.indices 143010=j from ix]
  have ds:scaleWordAddress c side=scales+j:=by
    unfold scaleWordAddress scales
    rw [cur0.ports _ (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide),show c.indices 143010=j from ix]
  have top:c.indices 125=a.indices 125:=cur0.ports _ (by decide) (by decide) (by decide)
  change g.memory (scaleWordAddress c side)=P at sc
  change ∀ k<w,NLAPolynomialDegree.readComplex g.memory (panelRowAddress c side w) k=originalOutputWord D z pick side (lab j) P k at words
  change ∀ x,x<c.indices 125 → (x<panelRowAddress c side w ∨ panelRowAddress c side w+2*w≤x) → x≠scaleWordAddress c side → g.memory x=c.memory x at frame
  rw [db] at words
  rw [db,ds,top] at frame
  rw [ds] at sc
  have ok:originalScaleOK D z pick side (lab j) P:=⟨bin,pos,norm,bnd⟩
  obtain ⟨rs,kept⟩:=publish_target_row_progress cur0.rows lt src.layout.afterRows src.layout.afterScales P sc ok words frame
  refine ⟨_,_,run,?_,stop,(ports _ (by decide) (by decide)).trans ix,
    (ports _ (by decide) (by decide)).trans ct,(ports _ (by decide) (by decide)).trans unit,⟨?_,?_,rs⟩⟩
  · change u≤11*Nat.clog 2 (n+1)+56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+176 at bill
    rw [Nat.add_mul,one_mul];unfold ordinalBill;omega
  · intro k hk noJ noL
    simpa [countedLoopBump,relocateState,Function.update_of_ne noJ] using (ports k hk noL).trans (cur0.ports k hk noJ noL)
  · intro x hx outside;obtain ⟨old,earlier⟩:=kept x hx outside;exact old.trans (cur0.outside x hx earlier)
end NLARootBatch.Packed
end
