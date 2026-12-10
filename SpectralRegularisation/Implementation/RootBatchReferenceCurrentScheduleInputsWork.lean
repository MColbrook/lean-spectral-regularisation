module

public import SpectralRegularisation.Implementation.RootBatchReferenceScheduleTraversalBookWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem current_coarse_schedule {n d p floor top base T B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a g:MachineState}
    (book:@CoarseScheduleBook n d p floor top base T B E side x R a)(j:Fin (n-d))(v:SchedulePrefix book h j.val g)(hl:h≤T)(arena:B≤E):
    TicketSpatialSource x T base top g ∧ SpatialLevelReady x h base g ∧ recordOf side g+12≤top ∧
    ∃ ws:FirstCellRank x h j→PublishedWindow p floor (recordOf side g) top x h j R g.memory,
      ∀ y, (ws y).rows=(book.win h hl j y).rows:=by
  classical
  have source:TicketSpatialSource x T base top g:=by
    apply book.source.transport
    · intro k member
      have all:∀ l,l∈ticketSourcePorts → scheduleRankIx l ∧ l≠190345:=by decide +kernel
      exact v.ix k (all k member).1 (all k member).2
    · intro z lt;exact v.frozen z (lt.trans_le book.before)
  have head:g.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=v.ix _ (by cases side <;> decide +kernel) (by cases side <;> decide)
  have addr:recordOf side g=descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val:=by
    simp only [recordOf,head,v.count,v.level,v.row]
  have hdr:recordOf side g+12≤top:=addr.symm ▸ book.fits h hl j
  have room:top≤E:=book.before.trans arena
  have ready:SpatialLevelReady x h base g:=⟨source.size,v.level,source.stride,source.ptr,source.depth,source.leaves,v.radix,
    v.front.symm ▸ (source.room h hl).trans room,source.levels h hl⟩
  have family(y:FirstCellRank x h j):∃ w:PublishedWindow p floor (recordOf side g) top x h j R g.memory,w.rows=(book.win h hl j y).rows:=by
    let w:=book.win h hl j y
    let live:=cachedWindowCopy w (book.fits h hl j) (fun z lt=>v.frozen z (lt.trans_le book.before))
    obtain ⟨m,eq,_⟩:=exact_window_stamp live addr.symm
    exact ⟨m,eq⟩
  exact ⟨source,ready,hdr,fun y=>Classical.choose (family y),fun y=>Classical.choose_spec (family y)⟩
end NLARootBatch.MomentGeometry
end
