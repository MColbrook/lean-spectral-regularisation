module

public import SpectralRegularisation.Implementation.RootBatchReferenceExecuteAtlasLevelWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFineAtlasLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 27000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
theorem all_fine_moments_at_coarse {n d p floor top start T r s B E h:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)
    (i:Fin (n-d)) (ic:FirstCellRank x h i) 
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val h B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1)(positive:0<a.indices 192101)
    (rows:(T+1)*(n-d)*(r*s)≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z)

    (zero:a.indices 192467=0)(height:a.indices 192468=T+1-h)
    (ticketRoom:a.indices 192460+2*((T+1-h)*(bk.record h h0 i ic).rows.length)≤a.indices 192100)
    (tickets:∀v,v<T+1-h → ∀o:Fin (bk.record h h0 i ic).rows.length,PairTicket x (h+v) (bk.record h h0 i ic).rows[o.val]
      (a.indices 192460+2*(v*(bk.record h h0 i ic).rows.length+o.val)) a.memory)
    (ranges:∀g,g≤T → ∀ j:Fin (n-d),FirstCellRank x g j → ∃l u,LocatedRange x g (sortedRankCell x g j) l u):
    let k:=n-d
    let q:=r*s
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let I:=bk.record h h0 i ic
    let A:=a.indices 192100
    let D:=a.indices 192101
    let L:=fineAtlasScene x U G T h i I.rows top (a.indices 192460) A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) (by omega) rows
    ∃t f,execute (coreAtlasLevels side) t {a with pc:=0}=some f ∧ Halted (coreAtlasLevels side) f ∧
      t≤(T+1-h)*(I.rows.length*ticketRowRate k top q+10)+1 ∧ AtlasFinePrefix L a h I.rows.length (T+1-h) f ∧
      ∀g,h≤g → g≤T → completeLevelMoment (s:=s) x U G h g i I.rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  classical
  intro k q G I A D L
  have one(v:ℕ)(lt:v<T+1-h)(st:MachineState)(vord:st.indices 192467=v)(maxv:st.indices 192468=T+1-h)
      (hist0:AtlasFinePrefix L a h I.rows.length v st):
      ∃t f,execute (atlasLevelBody side) t {st with pc:=0}=some f ∧ Halted (atlasLevelBody side) f ∧ t≤L.fee v ∧
        f.indices 192460=st.indices 192460+2*I.rows.length ∧ f.indices 190345=h+v+1 ∧ f.indices 192467=v+1 ∧
        st.indices 31≤f.indices 31 ∧ (∀z,atlasLevelKept z → f.indices z=st.indices z) ∧
        (∀z,z<A → f.memory z=st.memory z) ∧ (∀z,z<st.indices 31 → ¬L.touched v z → f.memory z=st.memory z) ∧ L.hit v f.memory:=by
    let st0:MachineState:={st with pc:=0}
    have keep(z:ℕ)(k:atlasLevelKept z):st0.indices z=a.indices z:=hist0.ix z k
    have ab:st0.indices 192100=A:=keep 192100 (by decide +kernel)
    have wd:st0.indices 192101=D:=keep 192101 (by decide +kernel)
    have ptr:st0.indices 192460=a.indices 192460+2*(v*I.rows.length):=hist0.cursor
    have control:ActivePairControls st0 side k q (seed.indices (gramDirectoryPort side)) h i.val (h+v) B E I.cols.length I.rows.length I.invPtr:=
      ⟨(keep _ (by decide +kernel)).trans ctl.dimension,(keep _ (by decide +kernel)).trans ctl.liveDimension,
       (keep _ (by decide +kernel)).trans ctl.features,(keep _ (by cases side <;>decide +kernel)).trans ctl.directory,
       (keep _ (by decide +kernel)).trans ctl.coarseLevel,(keep _ (by decide +kernel)).trans ctl.coarseRank,hist0.level,
       (keep _ (by decide +kernel)).trans ctl.Fbase,(keep _ (by decide +kernel)).trans ctl.Pbase,(keep _ (by decide +kernel)).trans ctl.stride,
       (keep _ (by decide +kernel)).trans ctl.colCount,(keep _ (by decide +kernel)).trans ctl.rowCount,(keep _ (by decide +kernel)).trans ctl.inverse⟩
    have tickEnd:st0.indices 192460+2*I.rows.length≤A:=by
      have le:=Nat.mul_le_mul_right I.rows.length lt
      change (v+1)*I.rows.length≤(T+1-h)*I.rows.length at le
      rw [Nat.add_mul,Nat.one_mul] at le
      change a.indices 192460+2*((T+1-h)*I.rows.length)≤A at ticketRoom
      rw [ptr];omega
    have book(o:Fin I.rows.length):PairTicket x (h+v) I.rows[o.val] (st0.indices 192460+2*o.val) st0.memory:=by
      have e:st0.indices 192460+2*o.val=a.indices 192460+2*(v*I.rows.length+o.val):=by rw [ptr];omega
      rw [e];apply (tickets v lt o).transport
      intro z low high
      apply hist0.frozen
      have oi:=o.isLt;rw [←e] at high;omega
    have fine:(h+v+1)*k*q≤st0.indices 192101:=by rw [wd];exact (Nat.mul_le_mul_right q (Nat.mul_le_mul_right k (by omega))).trans rows
    obtain ⟨t,f,go,hf,fee,endp,lev,bump,grow,ix,freeze,out,all⟩:=execute_atlas_level bk hist last final same h0 (g:=h+v) (by omega)
      i ic (by omega) control cached n1 unit (wd.symm ▸ positive) fine (wd.symm ▸ cols) (by rw [ab,wd];exact room.trans hist0.grows)
      (ab.symm ▸ previous) (by rw [ab];exact current.trans hist0.grows)
      (fun z lo=>(hist0.frozen z (lo.trans_le previous)).trans (frozen z lo))
      (ab.symm ▸ tickEnd) book rfl (ranges _ (by omega))
    exact ⟨t,f,go,hf,fee,endp,lev,bump.trans (congrArg (·+1) vord),grow,ix,
      fun z lo=>freeze z (ab.symm ▸ lo),fun z low ex=>out z low (by simpa only [ab,wd,L,fineAtlasScene] using ex),
      by simpa only [ab,wd,L,fineAtlasScene,completeLevelMoment] using all⟩
  obtain ⟨t,f,go,hf,fee,done⟩:=exec_atlas_fine_sweep side L h I.rows.length a zero height rfl ctl.fineLevel current room one
  refine ⟨t,f,go,hf,?_,done,?_⟩
  · simpa [L,fineAtlasScene,Nat.add_assoc,k,q] using fee
  · intro g start limit
    have stop:g-h<T+1-h:=by omega
    have val:=done.earlier (g-h) stop
    simpa only [L,fineAtlasScene,show h+(g-h)=g by omega] using val
end NLARootBatch.MomentGeometry
end
