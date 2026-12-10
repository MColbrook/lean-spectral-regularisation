module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentFeatureInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeaturePreviousWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

theorem advance_feature_prefix {n d p floor top start levels r s B E h:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a g:MachineState}
    (book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a)
    (j:Fin (n-d)) (v:FeaturePrefix book h j.val g) (hl:h<levels):
    ∃ t f,execute (featureRankStep side) t {g with pc:=0}=some f ∧ Halted (featureRankStep side) f ∧
      t≤featureRankPrice (n-d) top r s (occupiedDegree x h j) ∧ FeaturePrefix book h (j.val+1) f:=by
  classical
  let pc:MachineState:={g with pc:=0}
  have state:FeaturePrefix book h j.val pc:=feature_prefix_pc v 0
  obtain ⟨family,ready,header,ws,colSame⟩:=current_feature_inputs book j state hl
  obtain ⟨t,f,go,hf,cost,topF,step,all,iframe,ix,rr⟩:=executed_feature_rank side x U j R pc rfl family ready state.cursor state.frontier ws book.upper header
  refine ⟨t,f,go,hf,cost,⟨(ix _ (by decide)).trans state.level,step,(ix _ (by decide)).trans state.count,
    (ix _ (by decide)).trans state.total,(rr _ (by decide)).trans state.radix,topF,
    fun q safe ne=>(ix q safe).trans (state.ix q safe ne),fun q safe ne=>(rr q safe).trans (state.reals q safe ne),?_,?_⟩⟩
  · intro z low
    have le:B≤featureSlabSlot B (n-d) (r*s) h j.val:=Nat.le_add_right _ _
    exact (iframe z (Or.inl (low.trans_le le))).trans (state.frozen z low)
  · intro u ul i first earlier m ml c e
    by_cases current:u=h ∧ i=j
    · rcases current with ⟨rfl,rfl⟩
      have hit:=all first m (by simpa only [colSame first] using ml) c e
      simpa only [colSame first] using hit
    · have previous:featureEarlier h j.val u i.val:=by
        unfold featureEarlier at earlier ⊢
        by_cases hu:u=h
        · subst u
          have different:i.val≠j.val:=fun eq=>current ⟨rfl,Fin.ext eq⟩
          omega
        · omega
      let w:=book.record u ul i first
      have bound:w.cols.length≤n-d:=(cached_cell_count w).trans_le (cached_cell_count_le x u _)
      have unchanged:=feature_prior_words c e (feature_earlier_order i previous) bound ml (fun z below=>iframe z (Or.inl below))
      exact unchanged.trans (state.computed u ul i first previous m ml c e)
end NLARootBatch.MomentGeometry
end
