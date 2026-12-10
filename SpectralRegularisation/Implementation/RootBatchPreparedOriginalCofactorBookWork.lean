module

public import SpectralRegularisation.Implementation.RootBatchStoredOrdinalCofactorBookWork
public import SpectralRegularisation.Implementation.RootBatchMarkedSourceToLaneInputsWork
public import SpectralRegularisation.Implementation.RootBatchCompleteBothMarkedCofactorsWork
public import SpectralRegularisation.Implementation.RootBatchCompletedTargetBufferSpansWork
public import SpectralRegularisation.Implementation.RootBatchCofactorLaneTotalClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
def prepareMarkedCofactorBook:=sequenceProgram allocateAndBoundTargets bothOriginalCofactorLanes
theorem physically_prepare_marked_cofactors {p:Parameters} {r s m:ℕ} {D:SourceData p.n r s} {z:Fin p.n→ℂ} {pick:Selected D z} (ids:Fin m→Fin p.n)
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (H:D.H≤(2:ℝ)^(targetEnvelope p.n p.L)) (a:MachineState)
    (pc:a.pc=0) (level:a.indices 91010=p.L) (input:MarkedCofactorSources D z pick ids a):
    ∃ t f,execute prepareMarkedCofactorBook t a=some f ∧ Halted prepareMarkedCofactorBook f ∧
      t≤m*(11600*p.L+95*(r+s))+41 ∧ StoredCofactorBook D z pick ids f ∧ SourceTargetBuffers a f p.n m r s ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  classical
  obtain ⟨b,setup,hb,alloc,mem,src⟩:=allocate_target_lane_inputs pc input
  let c:={b with pc:=0}
  let lab:ℕ→Fin p.n:=fun j=>if q:j<m then ids ⟨j,q⟩ else ⟨0,by have g:=p.order;omega⟩
  have agree (j:Fin m):lab j.val=ids j:=by simp [lab,j.isLt]
  have labels:(fun j:Fin m=>lab j.val)=ids:=funext agree
  have ready (side:Bool):TargetLaneInputs D z pick (fun j:Fin m=>lab j.val) side (targetEnvelope p.n p.L) (a.indices 31) c:=by
    rw [labels,←level];exact (src side).transport (fun _ _ _ _=>rfl) (fun _ _=>rfl)
  have ranges:IndependentTargetRanges c m r s:=by
    have p0:=independent_ranges_of_allocation alloc
    rw [input.count,input.rightWidth,input.leftWidth] at p0
    exact ⟨p0.rightToLeft,p0.leftToScale,p0.splitScale,p0.room⟩
  obtain ⟨u,f,exec,halt,bill,_,target,old,ctrl⟩:=both_original_cofactor_lanes near H c rfl ready ranges alloc.ordinal (alloc.count.trans input.count) alloc.one
  let out:=relocateState allocateAndBoundTargets.length f
  have ports (k:ℕ) (hk:k∈targetProtectedPorts) (n0:k≠143010) (n1:k≠184200):out.indices k=b.indices k:=ctrl k hk n0 n1
  have rows (side:Bool):TargetRowsDone out.memory (out.indices (sourcePort side 177018)) (out.indices (savedScalePort side)) (if side then s else r) m
      (fun j=>originalScaleOK D z pick side (lab j)) (fun j=>originalOutputWord D z pick side (lab j)):=by
    have p0:=ports (sourcePort side 177018) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
    have p1:=ports (savedScalePort side) (by cases side <;> decide) (by cases side <;> decide) (by cases side <;> decide)
    rw [p0,p1];exact target side
  have book:StoredCofactorBook D z pick ids out:=by
    rw [←labels]
    exact book_of_published_rows ((ports _ (by decide) (by decide) (by decide)).trans (alloc.rightWidth.trans input.rightWidth))
      ((ports _ (by decide) (by decide) (by decide)).trans (alloc.leftWidth.trans input.leftWidth))
      ((ports _ (by decide) (by decide) (by decide)).trans (alloc.count.trans input.count)) rows
  have buffers:=buffers_from_completed_lanes (src false).dimension input.count input.rightWidth input.leftWidth alloc ports
  have limit:=both_target_lanes_clock p m r s
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ setup hb exec,halted_sequence _ _ _ halt,by omega,book,buffers,?_⟩
  intro x hx;exact (old x hx).trans (congrFun mem x)
end NLARootBatch.Packed
end
