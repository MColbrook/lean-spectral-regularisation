module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentAtlasInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAdvanceSchedulePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
theorem run_loaded_coarse {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}
    {R:ℕ → ℕ → ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(live:AtlasCurrent a g)(pc:g.pc=0)(hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i)
    (dim:g.indices 190522=n-d)(lh:g.indices 192400=h)(jr:g.indices 192401=i.val)
    (col:g.indices 192402=(bk.record h hl i first).cols.length)(row:g.indices 192403=(bk.record h hl i first).rows.length)
    (inv:g.indices 192404=(bk.record h hl i first).invPtr):
    let k:=n-d
    let q:=r*s
    let I:=bk.record h hl i first
    let A:=a.indices 192100
    let D:=a.indices 192101
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃ t f,execute (executeCoarseAtlas side) t g=some f ∧ Halted (executeCoarseAtlas side) f ∧
      t≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+15 ∧ g.indices 31≤f.indices 31 ∧
      (∀z,coarseAtlasKept z → f.indices z=g.indices z) ∧ (∀z,z<A → f.memory z=g.memory z) ∧
      (∀z,z<g.indices 31 → (∀v,h≤v → v≤T → ¬coarsePairTouch A D k q v h i.val z) → f.memory z=g.memory z) ∧
      ∀v,h≤v → v≤T → completeLevelMoment (s:=s) x U G h v i I.rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  classical
  intro k q I A D G
  have ctl:ActivePairControls g side k q (seed.indices (gramDirectoryPort side)) h i.val (g.indices 190345) B E I.cols.length I.rows.length I.invPtr:=
    ⟨(live.ix _ (by decide +kernel)).trans ctx.dimension,dim,(live.ix _ (by decide +kernel)).trans ctx.featureWidth,
     (live.ix _ (by cases side <;> decide +kernel)).trans ctx.directory,lh,jr,rfl,(live.ix _ (by decide +kernel)).trans ctx.featureBase,
     (live.ix _ (by decide +kernel)).trans ctx.prodBase,(live.ix _ (by decide +kernel)).trans ctx.prodStride,col,row,inv⟩
  have ga:g.indices 192100=A:=live.ix 192100 (by decide +kernel)
  have gd:g.indices 192101=D:=live.ix 192101 (by decide +kernel)
  have tb:g.indices 191520=a.indices 191520:=live.ix 191520 (by decide +kernel)
  have wt:I.rows.length≤k:=by simpa only [Fintype.card_fin] using List.Nodup.length_le_card I.uniqueR
  have ticketLimit:= (atlas_schedule_limit (b:=a.indices 191520) hl i.isLt wt).trans ctx.scheduleRoom
  have tr(v:ℕ)(vi:v<T+1-h)(o:Fin I.rows.length):PairTicket x (h+v) I.rows[o.val]
      (pairScheduleBase (g.indices 191520) T k h i.val+2*(v*I.rows.length+o.val)) g.memory:=by
    rw [tb];apply (ctx.tickets h hl i first v vi o).transport
    intro z low high
    exact live.freeze z ((high.trans_le (ticket_word_fits vi o.isLt)).trans_le ticketLimit)
  have enough:A≤g.indices 31:=((Nat.le_add_right _ _).trans ctx.arena).trans live.grow
  obtain ⟨t,f,go,hf,fee,grow,ix,fr,ext,done⟩:=complete_coarse_atlas bk ctx.featuresDone ctx.featureEnd ctx.productsEnd ctx.sameFeatures
    hl i first ctl (ctx.products h hl i first) ctx.npos ctx.unit (gd.symm ▸ ctx.positive) (gd.symm ▸ ctx.capacity)
    (gd.symm ▸ atlas_coarse_fits hl i.isLt ctx.capacity) (by rw [ga,gd];exact ctx.arena.trans live.grow)
    (ga.symm ▸ ctx.oldLive) (ga.symm ▸ enough)
    (fun z lo=>(live.freeze z (lo.trans_le ctx.oldLive)).trans (ctx.frozen z lo)) pc
    ((live.ix 190302 (by decide +kernel)).trans ctx.space.height) ((live.ix 191522 (by decide +kernel)).trans ctx.scheduleStride)
    (by rw [ga,tb];exact ticketLimit) tr (fun v vl j _=>ctx.ranges v vl j)
  exact ⟨t,f,go,hf,fee,grow,ix,fun z lo=>fr z (ga.symm ▸ lo),
    fun z fit ok=>ext z fit (by simpa only [ga,gd] using ok),by simpa only [ga,gd] using done⟩
end NLARootBatch.MomentGeometry
end
