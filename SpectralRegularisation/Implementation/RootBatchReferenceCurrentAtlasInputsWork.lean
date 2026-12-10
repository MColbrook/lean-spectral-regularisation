module

public import SpectralRegularisation.Implementation.RootBatchReferenceIndexedAtlasRanksWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteAtlasInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
theorem AtlasInput.ranges {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}
    {R:ℕ → ℕ → ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(h:ℕ)(ht:h≤T)(j:Fin (n-d)):
    ∃l u,LocatedRange x h (sortedRankCell x h j) l u:=by
  let src:=ctx.space
  let t:MachineState:={a with indices:=Function.update a.indices 190345 h,registers:=Function.update a.registers 190368 ((2:ℝ)^h)}
  have low:top≤a.indices 31:=ctx.topOld.trans (ctx.oldLive.trans ((Nat.le_add_right _ _).trans ctx.arena))
  have ready:SpatialLevelReady x h start t:=⟨by simpa [t] using src.size,by simp [t],by simpa [t] using src.stride,
    by simpa [t] using src.ptr,by simpa [t] using src.depth,by simpa [t] using src.leaves,by simp [t],
    by simpa [t] using (src.room h ht).trans low,src.levels h ht⟩
  exact level_range_exists ready ctx.radius (sortedRankCell x h j)
theorem copy_atlas_window {n d p floor top addr ptr h:ℕ}{x:Fin (n-d) → ℂ}{R:ℕ → ℕ → ℂ}{i:Fin (n-d)}{a f:ℕ → ℝ}
    (I:PublishedWindow p floor addr top x h i R a)(eq:ptr=addr)(fit:addr+12≤top)(copy:∀z,z<top → f z=a z):
    ∃w:PublishedWindow p floor ptr top x h i R f,w.rows=I.rows ∧ w.cols=I.cols ∧ w.rowPtr=I.rowPtr ∧ w.invPtr=I.invPtr:=by
  subst ptr;exact ⟨cachedWindowCopy I fit copy,rfl,rfl,rfl,rfl⟩
structure AtlasCurrent (a f:MachineState):Prop where
  grow:a.indices 31≤f.indices 31
  ix:∀z,allAtlasKept z → f.indices z=a.indices z
  freeze:∀z,z<a.indices 192100 → f.memory z=a.memory z
theorem AtlasCurrent.pc {a g:MachineState}(v:AtlasCurrent a g)(pc:ℕ):AtlasCurrent a {g with pc:=pc}:=⟨v.grow,v.ix,v.freeze⟩
theorem transport_atlas_source {k T base top:ℕ}{x:Fin k → ℂ}{a g:MachineState}
    (s:TicketSpatialSource x T base top a)(v:AtlasCurrent a g)(below:top≤a.indices 192100):TicketSpatialSource x T base top g:=by
  apply s.transport
  · intro q mem
    have safe:∀z,z∈ticketSourcePorts → allAtlasKept z:=by decide +kernel
    exact v.ix q (safe q mem)
  · intro z low;exact v.freeze z (low.trans_le below)
end NLARootBatch.MomentGeometry
end
