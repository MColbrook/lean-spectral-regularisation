module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredNearCoarseWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLoadedAtlasCoarseWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
def mixedAtlasKept(z:ℕ):Prop:=allAtlasKept z ∧ singletonBetaIndexPrivate (some z)=false
instance(z:ℕ):Decidable (mixedAtlasKept z):=inferInstanceAs (Decidable (_∧_))
theorem AtlasInput.recover {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a f:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (v:AtlasInput bk feat old a)(growth:a.indices 31≤f.indices 31)
    (idx:∀z,mixedAtlasKept z → f.indices z=a.indices z)
    (mem:∀z,z<a.indices 192100 → f.memory z=a.memory z):AtlasInput bk feat old f:=by
  have before:=v.topOld.trans v.oldLive
  have base:=idx 192100 (by decide +kernel)
  have stride:=idx 192101 (by decide +kernel)
  have tickets0:=idx 191520 (by decide +kernel)
  refine ⟨v.featuresDone,v.featureEnd,v.productsEnd,v.sameFeatures,v.products,v.npos,v.unit,v.radius,?_,v.topOld,
    fun z lo=>(mem z (lo.trans_le before)).trans (v.sourceWords z lo),
    (idx _ (by cases side <;>decide +kernel)).trans v.directory,
    (idx _ (by decide +kernel)).trans v.dimension,(idx _ (by decide +kernel)).trans v.featureWidth,
    (idx _ (by decide +kernel)).trans v.featureBase,(idx _ (by decide +kernel)).trans v.prodBase,
    (idx _ (by decide +kernel)).trans v.prodStride,(idx _ (by decide +kernel)).trans v.scheduleStride,
    base.symm ▸ v.oldLive,fun z lo=>(mem z (lo.trans_le v.oldLive)).trans (v.frozen z lo),?_,
    stride.symm ▸ v.positive,stride.symm ▸ v.capacity,?_,?_⟩
  · apply v.space.transport
    · intro q member
      have safe:∀q,q∈ticketSourcePorts → mixedAtlasKept q:=by decide +kernel
      exact idx q (safe q member)
    · intro z lt;exact mem z (lt.trans_le before)
  · rw [base,stride];exact v.arena.trans growth
  · rw [tickets0,base];exact v.scheduleRoom
  · intro h hl i first u bound o
    rw [tickets0];apply (v.tickets h hl i first u bound o).transport
    intro z _ high
    let w:=bk.record h hl i first
    have count:w.rows.length≤n-d:=ordinal_width_bound w.rows w.uniqueR
    have limit:pairScheduleBase (a.indices 191520) T (n-d) h i.val+2*((T+1-h)*w.rows.length)≤a.indices 192100:=
      (atlas_schedule_limit hl i.isLt count).trans v.scheduleRoom
    exact mem z ((high.trans_le (ticket_word_fits bound o.isLt)).trans_le limit)
end NLARootBatch.MomentGeometry
end
