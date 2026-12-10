module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorAtlasProgramWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllFineMomentsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed NLABalancedRecoveryStageSequence
def coarseAtlasKept(q:ℕ):Prop:=startCoarseKeeps q ∧ atlasLevelKept q
instance(q:ℕ):Decidable (coarseAtlasKept q):=inferInstanceAs (Decidable (_∧_))
theorem complete_coarse_atlas {n d p floor top start T r s B E h:ℕ} {side:Bool} {x:Fin (n-d) → ℂ}
    {U:Fin (n-d) → Fin r → ℂ} {R:ℕ → ℕ → ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E  →  old.memory z=features.memory z) (h0:h<T+1)
    (i:Fin (n-d)) (ic:FirstCellRank x h i) 
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val (a.indices 190345) B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1)(positive:0<a.indices 192101)
    (rows:(T+1)*(n-d)*(r*s)≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31  →  a.memory z=old.memory z)


    (pc:a.pc=0)(Tword:a.indices 190302=T)(span:a.indices 191522=(T+1)*(n-d))
    (ticketRoom:pairScheduleBase (a.indices 191520) T (n-d) h i.val+2*((T+1-h)*(bk.record h h0 i ic).rows.length)≤a.indices 192100)
    (tickets:∀v,v<T+1-h  →  ∀o:Fin (bk.record h h0 i ic).rows.length,PairTicket x (h+v) (bk.record h h0 i ic).rows[o.val]
      (pairScheduleBase (a.indices 191520) T (n-d) h i.val+2*(v*(bk.record h h0 i ic).rows.length+o.val)) a.memory)
    (ranges:∀g,g≤T  →  ∀ j:Fin (n-d),FirstCellRank x g j  →  ∃l u,LocatedRange x g (sortedRankCell x g j) l u):
    let k:=n-d
    let q:=r*s
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let I:=bk.record h h0 i ic
    let A:=a.indices 192100
    let D:=a.indices 192101
    ∃t f,execute (executeCoarseAtlas side) t a=some f ∧ Halted (executeCoarseAtlas side) f ∧
      t≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+15 ∧ a.indices 31≤f.indices 31 ∧
      (∀z,coarseAtlasKept z → f.indices z=a.indices z) ∧ (∀z,z<A → f.memory z=a.memory z) ∧
      (∀z,z<a.indices 31 → (∀g,h≤g → g≤T → ¬coarsePairTouch A D k q g h i.val z) → f.memory z=a.memory z) ∧
      ∀g,h≤g → g≤T → completeLevelMoment (s:=s) x U G h g i I.rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  classical
  intro k q G I A D
  obtain ⟨b,go,hb,level,zero,height,ptr,mem,idx⟩:=start_coarse_sweeps a pc
  let b0:MachineState:={b with pc:=0}
  have keep(z:ℕ)(safe:startCoarseKeeps z):b0.indices z=a.indices z:=idx z safe
  have A0:b0.indices 192100=A:=keep 192100 (by decide)
  have D0:b0.indices 192101=D:=keep 192101 (by decide)
  have front:b0.indices 31=a.indices 31:=keep 31 (by decide)
  have m0:b0.memory=a.memory:=mem
  have p0:b0.indices 192460=pairScheduleBase (a.indices 191520) T k h i.val:=by
    simpa only [ctl.coarseLevel,ctl.coarseRank,ctl.dimension,span,pairScheduleBase,k] using ptr
  have controls:ActivePairControls b0 side k q (seed.indices (gramDirectoryPort side)) h i.val h B E I.cols.length I.rows.length I.invPtr:=
    ⟨(keep _ (by decide)).trans ctl.dimension,(keep _ (by decide)).trans ctl.liveDimension,(keep _ (by decide)).trans ctl.features,
    (keep _ (by cases side <;>decide)).trans ctl.directory,(keep _ (by decide)).trans ctl.coarseLevel,
    (keep _ (by decide)).trans ctl.coarseRank,level.trans ctl.coarseLevel,(keep _ (by decide)).trans ctl.Fbase,
    (keep _ (by decide)).trans ctl.Pbase,(keep _ (by decide)).trans ctl.stride,(keep _ (by decide)).trans ctl.colCount,
    (keep _ (by decide)).trans ctl.rowCount,(keep _ (by decide)).trans ctl.inverse⟩
  obtain ⟨t,f,run,stop,price,out,all⟩:=all_fine_moments_at_coarse bk hist last final same h0 i ic controls cached n1 unit
    (D0.symm ▸ positive) (D0.symm ▸ rows) (D0.symm ▸ cols) (by rw [A0,D0,front];exact room) (A0.symm ▸ previous)
    (by rw [A0,front];exact current) (fun z low=>(congrFun m0 z).trans (frozen z low)) zero
    (by simpa only [Tword,ctl.coarseLevel] using height) (by rw [p0,A0];exact ticketRoom)
    (by intro v vl o;rw [p0,m0];exact tickets v vl o) ranges
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ stop,?_,front ▸ out.grows,
    fun z both=>(out.ix z both.2).trans (keep z both.1),fun z low=>(out.frozen z (A0.symm ▸ low)).trans (congrFun m0 z),?_,?_⟩
  · change 13+1+t≤_;dsimp only [I,k,q];omega
  · intro z fit ext
    apply Eq.trans _ (congrFun m0 z)
    apply out.outside z (front.symm ▸ fit)
    intro v lim
    have clear:=ext (h+v) (by omega) (by omega)
    simpa only [fineAtlasScene,A0,D0] using clear
  · intro g gl gr
    simpa only [A0,D0,relocateState,k,q,G,I] using all g gl gr
end NLARootBatch.MomentGeometry
end
