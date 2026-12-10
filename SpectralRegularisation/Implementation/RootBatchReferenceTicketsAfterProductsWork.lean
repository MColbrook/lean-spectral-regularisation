module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalPairScheduleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasInputWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentComputedColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
structure AtlasTicketState {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed:MachineState}(bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed)
    (old a:MachineState):Prop where
  source:TicketSpatialSource x T start top a
  words:∀z,z<top → a.memory z=seed.memory z
  directory:a.indices (gramDirectoryPort side)=seed.indices (gramDirectoryPort side)
  endAddr:a.indices 31=pairScheduleEnd (old.indices 31) T (n-d)
  base:a.indices 191520=old.indices 31
  stride:a.indices 191522=(T+1)*(n-d)
  frozen:∀z,z<old.indices 31 → a.memory z=old.memory z
  features:a.indices 192300=B
  products:a.indices 192200=E
  productStride:a.indices 192201=productSlotSize (n-d) (r*s)
  width:a.indices 192302=r*s
  tickets:∀h (hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i) v,v<T+1-h →
    ∀o:Fin (bk.record h hl i first).rows.length,PairTicket x (h+v) (bk.record h hl i first).rows[o.val]
      (pairScheduleBase (a.indices 191520) T (n-d) h i.val+2*(v*(bk.record h hl i first).rows.length+o.val)) a.memory
theorem tickets_after_measured_products {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed old:MachineState}(bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed)
    (source:TicketSpatialSource x T start top old)(dir:old.indices (gramDirectoryPort side)=seed.indices (gramDirectoryPort side))
    (original:∀z,z<top → old.memory z=seed.memory z)(room:top≤old.indices 31)
    (layout:ProductLayout E B (n-d) (r*s) (T+1) old)(rad:∀i,‖x i‖≤2):
    let k:=n-d
    ∃t f,execute (originalPairSchedule side) t {old with pc:=0}=some f ∧ Halted (originalPairSchedule side) f ∧
      t≤(T+1)*((T+1)*(6561*k*(38*Nat.clog 2 (k+1)+133)+10*k)+k*(120+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1))+9)+19 ∧
      AtlasTicketState bk old f:=by
  classical
  intro k
  let a:MachineState:={old with pc:=0}
  have ctx:TicketSpatialSource x T start top a:=source.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have fits(h:ℕ)(hl:h≤T)(i:Fin k):descriptorAddress (a.indices (gramDirectoryPort side)) k h i.val+12≤top:=by
    change descriptorAddress (old.indices (gramDirectoryPort side)) k h i.val+12≤top
    rw [dir];exact bk.fits h (by omega) i
  have revised(h:ℕ)(hl:h≤T)(i:Fin k)(yes:FirstCellRank x h i):∃w:PublishedWindow p floor
      (descriptorAddress (a.indices (gramDirectoryPort side)) k h i.val) top x h i R a.memory,
        w.rows=(bk.record h (by omega) i yes).rows:=by
    let w:=bk.record h (by omega) i yes
    let w1:=cachedWindowCopy w (bk.fits h (by omega) i) original
    obtain ⟨w2,e,_⟩:=exact_window_stamp w1 (congrArg (fun b=>descriptorAddress b k h i.val) dir.symm)
    exact ⟨w2,e⟩
  let win:=fun h hl i first=>Classical.choose (revised h hl i first)
  obtain ⟨t,f,ex,hf,fee,front,base,limit,stride,frozen,ix,tickets⟩:=original_pair_schedule side x R a rfl ctx fits win room rad
  have kept(q:ℕ)(one:beginSI q)(two:scheduleRankIx q)(ne:q≠190345):f.indices q=old.indices q:=ix q one two ne
  have src:TicketSpatialSource x T start top f:=source.transport (by
    intro q inside
    have keep:∀q,q∈ticketSourcePorts → beginSI q ∧ scheduleRankIx q ∧ q≠190345:=by decide +kernel
    exact kept q (keep q inside).1 (keep q inside).2.1 (keep q inside).2.2) (fun z lo=>frozen z (lo.trans_le room))
  refine ⟨t,f,ex,hf,fee,src,fun z lo=>(frozen z (lo.trans_le room)).trans (original z lo),
    (kept _ (by cases side <;>decide) (by cases side <;>decide +kernel) (by cases side <;>decide)).trans dir,
    front,base,stride,frozen,(kept _ (by decide) (by decide +kernel) (by decide)).trans layout.Fstart,
    (kept _ (by decide) (by decide +kernel) (by decide)).trans layout.start,
    (kept _ (by decide) (by decide +kernel) (by decide)).trans layout.stride,
    (kept _ (by decide) (by decide +kernel) (by decide)).trans layout.Fwidth,?_⟩
  intro h hl i yes v hv o
  have e:(win h (by omega) i yes).rows=(bk.record h hl i yes).rows:=Classical.choose_spec (revised h (by omega) i yes)
  let ord:Fin (win h (by omega) i yes).rows.length:=⟨o.val,by rw [e];exact o.isLt⟩
  have hit:=tickets h (by omega) i yes v hv ord
  simpa only [base,e,ord] using hit
end NLARootBatch.MomentGeometry
end
