module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBothOriginalBanksWork
public import SpectralRegularisation.Implementation.RootBatchSourceBoundsThroughQTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
  NLAResolventTrueVectors NLARootBatch.GroupDriver
open scoped Matrix.Norms.L2Operator InnerProduct

theorem original_ranges_through_dense_copies {p:Parameters}{A base:CMatrix p.n}{j v T:ℕ}{s ready selected h:MachineState}
    (obs:RoundObservation p A base j s ready selected)(controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected)(done:Halted secondSelector selected)(flag:selected.indices 114016=2)
    (actual:execute actualBatchPreparedR T {selected with pc:=0}=some h)(halted:Halted actualBatchPreparedR h):
    s.indices 31≤h.indices 114003 ∧ s.indices 31≤h.indices 114352 ∧ s.indices 31≤h.indices 180013:=by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let lev:=orderedLevel levels
  obtain ⟨u,a,z,Q,R,U,V,q,raw,first,ha,ct,cq,cu,record,basis,unused,right,left,hea,old,keep,
    dim,cnt,view,rows,dir,qword,rword,dense,sp,rLive,rBound,vBound,fresh,sourceLow,originalWords⟩:=
    final_q_storage_from_observed_batch obs controls scan done flag
  have pre:=before_r_from_factor_words right left hea old keep dim cnt rows dir rword dense rLive rBound vBound
  let a0:MachineState:={a with pc:=0}
  have pre0:BeforeObservedR (orderedLevel levels) (fun side=>if side then V else R) a0:=
    ⟨pre.positive,pre.dim,pre.count,pre.metadata,pre.records,pre.separate,pre.sourceLive,pre.source,pre.bound,pre.budget⟩
  obtain ⟨w,g,second,hg,checks,fin,floor,count,frame,ports,time⟩:=rows_ready_from_dense_banks pre0 rfl
  have bounds:=retained_source_bounds_after_q obs controls scan done flag first ha
  have both:=execute_sequence _ _ _ _ _ _ _ first ha second
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual both halted (halted_sequence _ _ _ hg)).2
  rw [eq];change s.indices 31≤g.indices 114003 ∧ s.indices 31≤g.indices 114352 ∧ s.indices 31≤g.indices 180013
  have fixed(i:ℕ)(hi:i∈[114003,114352,180013]):g.indices i=a.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> exact ports _ (by decide) (by decide)
  rw [fixed 114003 (by decide),fixed 114352 (by decide),fixed 180013 (by decide)];exact bounds
end NLARootBatch.FinalQ
end
