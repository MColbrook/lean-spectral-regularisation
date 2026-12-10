module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTraversalStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

theorem feature_window_address {n d p floor a b top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m:ℕ→ℝ}
    (w:PublishedWindow p floor a top x h j R m) (eq:a=b):
    ∃ u:PublishedWindow p floor b top x h j R m, u.cols=w.cols:=by
  subst b
  exact ⟨w,rfl⟩

theorem current_feature_inputs {n d p floor top start levels r s B E h:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a g:MachineState}
    (book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a)
    (j:Fin (n-d)) (v:FeaturePrefix book h j.val g) (hl:h<levels):
    FeatureFamily side x U s B E g ∧ SpatialLevelReady x h start g ∧ recordOf side g+12≤top ∧
    ∃ windows:FirstCellRank x h j → PublishedWindow p floor (recordOf side g) top x h j R g.memory,
      ∀ first,(windows first).cols=(book.record h hl j first).cols:=by
  classical
  have fam:FeatureFamily side x U s B E g:=book.input.copy (fun q inside=>v.ix q
    ⟨(family_port_safe inside).1,(family_port_safe inside).2⟩ (by
       cases side <;> simp [familyPorts,savedLowRank] at inside <;> omega)) v.frozen
  have room:=book.levelsFit h hl
  have table:StoredSpatialLevel x h (start+h*levelStorageWords (n-d)) g.memory:=
    (book.tables h hl).transport (fun z _ endp=>v.frozen z (endp.trans_le room))
  have rdy:SpatialLevelReady x h start g:=⟨fam.dimension,v.level,
    (v.ix _ (by decide) (by decide)).trans book.stride,(v.ix _ (by decide) (by decide)).trans book.base,
    (v.ix _ (by decide) (by decide)).trans book.depth,(v.ix _ (by decide) (by decide)).trans book.leaves,
    v.radix,v.frontier.symm ▸ room.trans book.room,table⟩
  have address:recordOf side g=descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val:=by
    unfold recordOf
    rw [v.count,v.level,v.cursor,v.ix (gramDirectoryPort side) (by cases side <;> decide) (by cases side <;> decide)]
  have fit:=book.fits h hl j
  refine ⟨fam,rdy,address.symm ▸ fit,?_⟩
  have one (first:FirstCellRank x h j): ∃ w:PublishedWindow p floor (recordOf side g) top x h j R g.memory,
      w.cols=(book.record h hl j first).cols:=by
    let new:=cachedWindowCopy (book.record h hl j first) fit (fun z bound=>v.frozen z (bound.trans_le book.upper))
    obtain ⟨w,hw⟩:=feature_window_address new address.symm
    exact ⟨w,hw⟩
  exact ⟨fun first=>Classical.choose (one first),fun first=>Classical.choose_spec (one first)⟩
end NLARootBatch.MomentGeometry
end
