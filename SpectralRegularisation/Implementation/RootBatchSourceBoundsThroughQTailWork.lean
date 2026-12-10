module

public import SpectralRegularisation.Implementation.RootBatchSortedBoundsThroughQRWork
public import SpectralRegularisation.Implementation.RootAssemblyQOriginalBatchRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootMixedQR
open scoped Matrix.Norms.L2Operator InnerProduct

theorem retained_source_bounds_after_q {p:Parameters}{A base:CMatrix p.n}{j v T:ℕ}{s ready selected h:MachineState}
    (obs:RoundObservation p A base j s ready selected)(controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected)(done:Halted secondSelector selected)(flag:selected.indices 114016=2)
    (actual:execute actualBatchWithFinalQ T {selected with pc:=0}=some h)(halted:Halted actualBatchWithFinalQ h):
    s.indices 31≤h.indices 114003 ∧ s.indices 31≤h.indices 114352 ∧ s.indices 31≤h.indices 180013:=by
  obtain ⟨u,z,Q,R,U,V,first,hz,ct,cq,cu,uq,uu,qword,rword,dense,count,source,rows,dim,dirSpan,qrSpace,rSpace,rBound,vBound,_⟩:=
    usable_factors_from_batch_exit obs controls scan done flag
  let a:MachineState:={z with pc:=0}
  have leftSpan:=dense.separate
  have leftEnd:=dense.live
  have live(side:Bool):a.indices (qPort side)+2*(p.n*p.n)≤a.indices 31:=by
    cases side
    · change z.indices 178240+denseSize p.n≤z.indices 31;omega
    · change z.indices 178110+denseSize p.n≤z.indices 31;omega
  have n1:1≤p.n:=by have :=p.order;omega
  have er:=plain_q_entries a false Q qword uq
  have el:=plain_q_entries a true U dense.columns uu
  have units(side:Bool):∀ i<p.n,∀ j<p.n,‖plainQ a side p.n i j‖≤1:=by cases side;exact er.1;exact el.1
  obtain ⟨w,g,q,raw,second,hg,time,records,entriesAt,unused,rs,ls,heap,old,keep⟩:=
    allocated_final_q_records a rfl p.n p.L n1 p.level_positive (level_floors p).2.1 dim live units

  have bounds:=measured_reference_cache_addresses obs controls scan done flag first hz
  have both:=execute_sequence actualBatchFactors allocateAndPackQ {selected with pc:=0} z g u w first hz second
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual both halted (halted_sequence _ _ _ hg)).2
  rw [eq];change s.indices 31≤g.indices 114003 ∧ s.indices 31≤g.indices 114352 ∧ s.indices 31≤g.indices 180013
  have fixed(i:ℕ)(hi:i∈[114003,114352,180013]):g.indices i=z.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> exact keep _ (by decide) (by decide) (by decide)
  rw [fixed 114003 (by decide),fixed 114352 (by decide),fixed 180013 (by decide)];exact bounds
end NLARootBatch.FinalQ
end
