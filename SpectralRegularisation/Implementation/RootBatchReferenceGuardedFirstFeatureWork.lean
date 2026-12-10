module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureRankPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

private theorem move_window {n d p floor record record' top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{m:ℕ→ℝ}
    (w:PublishedWindow p floor record top x h j R m) (e:record=record') :
    ∃ w':PublishedWindow p floor record' top x h j R m, w'.cols=w.cols ∧ w'.colPtr=w.colPtr:=by
  subst record'
  exact ⟨w,rfl,rfl⟩

theorem bare_feature_first {n d p floor top h base r s B E:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (U:Fin (n-d)→Fin r→ℂ)
    (j:Fin (n-d)) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0) (fam:FeatureFamily side x U s B E a)
    (ready:SpatialLevelReady x h base a) (jit:a.indices 190521=j.val) (first:FirstCellRank x h j)
    (w:PublishedWindow p floor (recordOf side a) top x h j R a.memory) (arena:top≤B) (head:recordOf side a+12≤top):
    let slot:=featureSlabSlot B (n-d) (r*s) h j.val
    ∃ t f,execute (guardedFeature side) t a=some f ∧ Halted (guardedFeature side) f ∧
      t≤featureRankPrice (n-d) top r s (occupiedDegree x h j)-3 ∧ f.indices 31=E ∧
      (∀ i (il:i<w.cols.length) (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory slot ((i*r+c.val)*s+e.val)=cellFeature x U h (sortedRankCell x h j) c e.val w.cols[i]) ∧
      (∀ y,y<slot ∨ slot+2*((occupiedDegree x h j*r)*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,publishedFeatureIxKept q → q∉rankIndexChanges → f.indices q=a.indices q) ∧
      ∀ q,publishedFeatureReKept q → q∉rankRealChanges → f.registers q=a.registers q:=by
  classical
  intro slot
  obtain ⟨t,b,pre,hb,tc,bm,rdy,flag,_,zero,bi,br⟩:=prepare_spatial_rank x h base j a pc ready jit
  let e:={b with pc:=0}
  have em:e.memory=a.memory:=bm
  have pro:FeatureFamily side x U s B E e:=fam.copy (fun q hit=>bi q (family_port_safe hit).2.1) (fun j _=>congrFun bm j)
  have addr:recordOf side e=recordOf side a:=by
    unfold recordOf;change descriptorAddress (b.indices _) (b.indices _) (b.indices _) (b.indices _)=_
    rw [bi (gramDirectoryPort side) (by cases side <;> decide),bi 190522 (by decide),bi 190345 (by decide),bi 190521 (by decide)]
  let w':PublishedWindow p floor (recordOf side a) top x h j R e.memory:=cachedWindowCopy w head (fun y _=>congrFun bm y)
  obtain ⟨wr,eq,ptr⟩:=move_window w' addr.symm
  change wr.cols=w.cols at eq
  change wr.colPtr=w.colPtr at ptr
  obtain ⟨v,f,body,hf,cp,_,front,all,keep,fi,fr⟩:=build_published_feature side x U j R e rfl wr (arena.trans_eq pro.slab.symm)
    rdy.level ((bi 190521 (by decide)).trans jit) pro.dimension pro.q pro.degrees pro.rank
    (pro.nodeRoom.trans_eq pro.slab.symm) (pro.matrixRoom.trans_eq pro.slab.symm) pro.pole pro.mat rdy.radix rdy.cx rdy.cy
  have run:=spatial_branch_true (buildPublishedFeature side) e f v rfl (flag.mpr first) zero body hf
  let g:={f with pc:=1+(buildPublishedFeature side).length}
  have stop:Halted (spatialBranch (buildPublishedFeature side)) g:=run.2
  have volume:w.cols.length=occupiedDegree x h j:=by simpa [occupiedDegree,first] using cached_cell_count w
  have colcap:w.cols.length≤n-d:=(cached_cell_count w).trans_le (cached_cell_count_le x h _)
  have c1:=Nat.clog_mono_right 2 (Nat.add_le_add_right colcap 1)
  have c2:=Nat.clog_mono_right 2 (show w.colPtr+1≤top+1 by have:=w.packed.colLive;omega)
  rw [eq,ptr] at cp
  have exactly:f.indices 31=E:=front.trans pro.limit
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hb run.1,halted_sequence _ _ _ stop,?_,exactly,?_,?_,?_,?_⟩
  · change t+1+(1+v+1)≤_;unfold featureRankPrice;rw [←volume];omega
  · intro i il c e0
    have src:=all i (by simpa only [eq] using il) c e0
    simpa only [slot,pro.slab,eq,relocateState] using src
  · intro y out;apply Eq.trans (b:=e.memory y) _ (congrFun em y)
    apply keep;simpa only [slot,pro.slab,eq,volume] using out
  · intro q keep same;exact (fi q keep).trans (bi q same)
  · intro q keep same;exact (fr q keep).trans (br q same)
end NLARootBatch.MomentGeometry
end
