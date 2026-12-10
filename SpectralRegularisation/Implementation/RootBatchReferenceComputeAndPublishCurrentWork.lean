module

public import SpectralRegularisation.Implementation.RootBatchReferenceDynamicAtlasClaimWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowWithGeometryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowSuffixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
  NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootGeneralCandidate
  NLARootBatch.OccupiedGroups NLARootBatch.Gather NLAFFTClientCauchyDenseCanonicalData Matrix
open scoped Matrix.Norms.L2Operator BigOperators
theorem compute_and_publish_from_current_source {p:Parameters}{A base:CMatrix p.n}{j r l F G τ floor start live:ℕ}{b ready sel:MachineState}
    (obs:RoundObservation p A base j b ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)
    (mw:D.W₀=physicalW p.n b)(mv:D.eigenvals=physicalValues p.n b)(z:Fin p.n→ℂ)(pick:Selected D z)(side:Bool)(R:ℕ→ℕ→ℂ)
    (s:MachineState)(pc:s.pc=0)(num:NumeratorInputs D G s)(fit:G≤s.indices 31)(raw:AbsoluteAdjugateSources D z pick s):
    processed_current_source_claim (F:=F) (G:=G) (τ:=τ) (floor:=floor) (start:=start) (live:=live) obs flag D mw mv z pick side R s:=by
  unfold processed_current_source_claim
  intro lv T d k prec x nb source words bank window query
  have hd:d≤p.n:=high_count_le _ _
  obtain ⟨t,a,ranks,origins,first,ha,cost,fam,grow,old,ports⟩:=compute_low_with_geometry obs flag D mw z pick s pc
    words.dimension words.cutoff hd num fit raw source
  let a0:MachineState:={a with pc:=0}
  have fixed(i:ℕ)(h:i∈staticCarry):a0.indices i=s.indices i ∧ a0.registers i=s.registers i:=ports i (List.mem_append_left _ (List.mem_append_left _ h))
  have gptr:a0.indices (gramDirectoryPort side)=s.indices (gramDirectoryPort side):=by cases side <;>exact (fixed _ (by decide)).1
  have mptr:a0.indices (mantissaPort side)=s.indices (mantissaPort side):=by cases side <;>exact (fixed _ (by decide)).1
  have frozen:StoredAtlasWindows prec T floor (a0.indices (gramDirectoryPort side)) (a0.indices 31) x R a0.memory:=by
    rw [gptr];exact window.copy grow (fun i _ hi=>old i (Nat.lt_of_lt_of_le hi window.room)) (fun i _ hi=>old i hi)
  have geom:QuerySource x T start live a0:=QuerySource.move (f:=a0) query (query.present.trans grow) (fun i hi=>old i (hi.trans_le query.present))
    (fun i h=>(ports i (List.mem_append_left _ (List.mem_append_right _ h))).1)
  have ig:IntegerGramBank p.n d prec R (a0.indices (mantissaPort side)) a0:=by rw [mptr];exact IntegerGramBank.copy (f:=a0) bank grow old
  have low:LowStoredAt D lv side d z pick (ranks side) (origins side) a0:=LowStoredAt.transport (f:=a0) (fam side) le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨_,rad,sep⟩:=observed_low_suffix_geometry obs flag D mv side τ
  obtain ⟨v,f,run,hf,fee,dim,counts,room,above,prev,qs,_,kept,_,entries⟩:=publish_current_atlas (origin:=origins side) (n:=p.n) (d:=d) (τ:=τ) (k:=ranks side) (s:=nb) (p:=prec) (start:=start) (live:=live) (floor:=floor) side D z pick lv R a0 rfl low geom frozen
    ((fixed _ (by decide)).1.trans words.terms) ((fixed _ (by decide)).1.trans words.width) ((fixed _ (by decide)).1.trans words.bits)
    ((fixed _ (by decide)).2.trans words.mesh) ((fixed _ (by decide)).2.trans words.shift) ((fixed _ (by decide)).2.trans words.radix)
    ig (by have:=p.order;omega) sep rad
  let out:=relocateState measuredLowWithGeometry.length f
  have up:a.indices 31≤out.indices 31:=above.trans ((Nat.le_add_right _ _).trans room)
  refine ⟨t,v,a,out,ranks,origins,execute_sequence _ _ _ _ _ _ _ first ha run,halted_sequence _ _ _ hf,cost,fee,
    fam,dim,counts,room,above,fun i hi=>(prev i (hi.trans_le grow)).trans (old i hi),?_,?_,entries⟩
  · exact QuerySource.move (f:=out) qs qs.present (fun _ _=>rfl) (fun _ _=>rfl)
  · intro orientation;apply LowStoredAt.transport (f:=out) (fam orientation) up prev
    intro j hj;apply kept;cases orientation <;>interval_cases j <;>decide
end NLARootBatch.MomentGeometry
end
