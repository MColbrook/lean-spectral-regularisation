module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalPairTicketWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialPrefixWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWriteTargetOffsetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
structure PairSweepInputs {n:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (h T B:ℕ) (a:MachineState):Prop where
  ready:SpatialLevelReady x h B a
  depth:a.indices 190302=T
  rowCount:a.indices 190481=rows.length
  rowWords:StoredOrdinals rows (a.indices 190480) a.memory
  rowFit:a.indices 190480+rows.length≤a.indices 31
  table:OrdinalBank n a
  pathFit:a.indices 190340+n*pathSize T≤a.indices 31
  path:∀ i,PathWords x T (a.indices 190340) a.memory i

theorem PairSweepInputs.copy {n h T B:ℕ} {x:Fin n→ℂ} {rows:List (Fin n)} {a f:MachineState}
    (w:PairSweepInputs x rows h T B a) (growth:a.indices 31≤f.indices 31)
    (ix:∀ q,ticketIndexKept q → f.indices q=a.indices q) (rr:∀ q,ticketRealKept q → f.registers q=a.registers q)
    (pre:∀ z,z<a.indices 31 → f.memory z=a.memory z):PairSweepInputs x rows h T B f:=by
  have old:=w.ready
  have level:SpatialLevelReady x h B f:=⟨(ix _ (by decide)).trans old.dimension,(ix _ (by decide)).trans old.level,
    (ix _ (by decide)).trans old.stride,(ix _ (by decide)).trans old.startAddr,(ix _ (by decide)).trans old.depth,
    (ix _ (by decide)).trans old.leaves,(rr _ (by decide)).trans old.radix,old.room.trans growth,
    old.stored.transport (fun z _ cap=>pre z (cap.trans_le old.room))⟩
  have ids:f.indices 190480=a.indices 190480:=ix _ (by decide)
  have tab:f.indices 190544=a.indices 190544:=ix _ (by decide)
  have pol:f.indices 190340=a.indices 190340:=ix _ (by decide)
  refine ⟨level,(ix _ (by decide)).trans w.depth,(ix _ (by decide)).trans w.rowCount,?_,?_,?_,?_,?_⟩
  · rw [ids];exact w.rowWords.transport (fun z _ endp=>pre z (endp.trans_le w.rowFit))
  · rw [ids];exact w.rowFit.trans growth
  · refine ⟨?_,?_⟩
    · rw [tab];exact w.table.bound.trans growth
    · intro y cap;rw [tab,pre _ (by have:=w.table.bound;omega)];exact w.table.words y cap
  · rw [pol];exact w.pathFit.trans growth
  · rw [pol];exact path_from_prefix x T _ (a.indices 31) _ _ w.pathFit pre w.path

theorem PairTicket.transport {n h B:ℕ} {x:Fin n→ℂ} {i:Fin n} {a f:ℕ→ℝ} (v:PairTicket x h i B a)
    (copy:∀ z,B≤z → z<B+2 → f z=a z):PairTicket x h i B f:=by
  obtain ⟨l,u,range,occ,lo,bit⟩:=v
  exact ⟨l,u,range,occ,(copy _ (by omega) (by omega)).trans lo,(copy _ le_rfl (by omega)).trans bit⟩
end NLARootBatch.MomentGeometry
end
