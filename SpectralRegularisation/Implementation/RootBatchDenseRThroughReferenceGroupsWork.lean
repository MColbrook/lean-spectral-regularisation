module

public import SpectralRegularisation.Implementation.RootBatchObservedDenseRDirectoryBoundsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalSourceBoundsThroughRWork
public import SpectralRegularisation.Implementation.RootBatchSourceBoundsAcrossReferenceGroupsWork
public import SpectralRegularisation.Implementation.RootAssemblyOriginalMomentLeftPointerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
  NLAResolventTrueVectors NLARootBatch.GroupDriver
open scoped Matrix.Norms.L2Operator InnerProduct

theorem dense_r_intervals_through_dense_copies {p:Parameters} {A base:CMatrix p.n} {j v T:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2)
    (actual:execute actualBatchPreparedR T {selected with pc:=0}=some h) (halted:Halted actualBatchPreparedR h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 183040 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 183040 := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  obtain ⟨u,a,z,Q,R,U,V,q,raw,first,ha,ct,cq,cu,record,basis,unused,right,left,hea,old,keep,
    dim,cnt,view,rows,dir,qword,rword,dense,sp,rLive,rBound,vBound,fresh,sourceLow,originalWords⟩:=
    final_q_storage_from_observed_batch obs controls scan done flag
  have pre:=before_r_from_factor_words right left hea old keep dim cnt rows dir rword dense rLive rBound vBound
  let a0:MachineState:={a with pc:=0}
  have pre0:BeforeObservedR (orderedLevel levels) (fun side=>if side then V else R) a0:=
    ⟨pre.positive,pre.dim,pre.count,pre.metadata,pre.records,pre.separate,pre.sourceLive,pre.source,pre.bound,pre.budget⟩
  obtain ⟨w,g,second,hg,checks,fin,floor,count,frame,ports,time⟩:=rows_ready_from_dense_banks pre0 rfl
  have bounds:=observed_final_q_dense_r_intervals obs controls scan done flag first ha
  have both:=execute_sequence _ _ _ _ _ _ _ first ha second
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual both halted (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 183040 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 183040
  have fixed(i:ℕ)(hi:i∈[178241,178111,183040]):g.indices i=a.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact ports _ (by decide) (by decide)
    · exact prepared_transposes_restore_left a0 rfl p.n pre0.dim
        (pre0.sourceLive false) (pre0.sourceLive true) second hg
    · exact ports _ (by decide) (by decide)
  rw [fixed 178241 (by decide),fixed 178111 (by decide),fixed 183040 (by decide)]
  exact bounds

theorem dense_r_intervals_through_reference_groups {p:Parameters} {A base:CMatrix p.n} {j v T r l G:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s)
    (mp:D.eigenvals=physicalValues p.n s) (num:NumeratorInputs D G s) (words:G≤s.indices 31)
    (actual:execute actualBatchGroupSources T {selected with pc:=0}=some h) (halted:Halted actualBatchGroupSources h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 183040 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 183040 := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let lev:=orderedLevel levels
  obtain ⟨u,a,Q,R,U,V,q,raw,first,ha,price,qr,ul,checks,records,basis,unused,count,dim0,dim,split,metaLow,
    initLow,fresh,before,keep,banks,src⟩:=both_r_directory_and_original_banks obs controls scan done flag
  let a0:MachineState:={a with pc:=0}
  have dir(side:Bool):RDirectoryReady lev side (extendR (if side then V else R)) a0:=by
    have h:=checks side
    exact ⟨h.positive,h.dimension,h.rowsStored,h.rows,h.width,h.live,h.budget,h.input,h.bound,h.floorLive,h.recordLow,h.metadataLow,h.arrayLow⟩
  have numA:NumeratorInputs D G a0:=by
    apply num.transport (g:=a0) (fun y hy=>before y (hy.trans_le words))
    intro k hk
    apply keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;>decide
  have view:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (a.indices 180013) a0:=by
    rw [mx,mw,mp];exact src.transport src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have number:a.indices 180012=groupCount lev:=count
  have arena:a.indices 183041=a.indices 183040+21*(groupCount lev+1):=by rw [split,number]
  have safeMeta:a.indices 180013≤a.indices 183040:=by omega
  obtain ⟨w,g,second,hg,wCost,grows,cache,frame⟩:=priced_original_group_sources obs flag D mw
    (fun side=>extendR (if side then V else R)) a0 rfl dim count safeMeta (words.trans initLow)
    (by change a.indices 183040+21*groupCount lev≤a.indices 183041;omega) view numA dir
  have ports:=all_group_sources_keep_ports second
  have bounds:=dense_r_intervals_through_dense_copies obs controls scan done flag first ha
  have both:=execute_sequence _ _ _ _ _ _ _ first ha second
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual both halted (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 183040 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 183040
  have fixed(i:ℕ)(hi:i∈[178241,178111,183040]):g.indices i=a.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;>exact ports _ (by decide)
  rw [fixed 178241 (by decide),fixed 178111 (by decide),fixed 183040 (by decide)]
  exact bounds
#print axioms dense_r_intervals_through_dense_copies
#print axioms dense_r_intervals_through_reference_groups
end NLARootBatch.FinalQ
end
