module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureTraversalTariffWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBeginFeatureTraversalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def originalFeatureSlab(side:Bool):=sequenceProgram (beginFeatureTraversal side) (fillFeatureSlab side)
structure OriginalFeatureScene {n d p floor T start r s:ℕ} (side:Bool) (x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ) (R:ℕ→ℕ→ℂ) (a:MachineState):Prop where
  depth:a.indices 190302=T
  dimension:a.indices 190490=n-d
  rank:a.indices (savedLowRank side)=r
  length:a.indices 190379=s
  stride:a.indices 190492=levelStorageWords (n-d)
  startAddr:a.indices 190491=start
  ht:a.indices 190425=Nat.clog 2 (n-d+1)
  leaves:a.indices 190365=2^Nat.clog 2 (n-d+1)
  nodeRoom:a.indices (savedLowRank side+3)+2*(n-d)≤a.indices 31
  matrixRoom:a.indices (savedLowRank side+1)+2*((n-d)*r)≤a.indices 31
  poles:∀ i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+3)) i.val=x i
  matrix:∀ (i:Fin (n-d)) (j:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+1)) (i.val*r+j.val)=U i j
  levelBounds:∀ h,h≤T → start+h*levelStorageWords (n-d)+levelStorageWords (n-d)≤a.indices 31
  tables:∀ h,h≤T → StoredSpatialLevel x h (start+h*levelStorageWords (n-d)) a.memory
  fits:∀ h,h≤T → ∀ j:Fin (n-d),descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val+12≤a.indices 31
  windows:∀ h,h≤T → ∀ j:Fin (n-d),FirstCellRank x h j → Nonempty (PublishedWindow p floor
    (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val) (a.indices 31) x h j R a.memory)

theorem original_feature_slab {n d p floor T start r s:ℕ} (side:Bool) (x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor T start r s side x U R a) (rad:∀ i,‖x i‖≤2):
    let B:=a.indices 31
    let E:=B+featureSlabSize T (n-d) (r*s)
    ∃ t f,execute (originalFeatureSlab side) t a=some f ∧ Halted (originalFeatureSlab side) f ∧
      t≤(T+1)*featureLevelFee (n-d) B r s+21 ∧ f.indices 31=E ∧ f.indices 192300=B ∧ f.indices 192301=E ∧
      (∀ z,z<B → f.memory z=a.memory z) ∧
      ∀ h (hl:h≤T) (j:Fin (n-d)) (first:FirstCellRank x h j), ∃ w:PublishedWindow p floor
        (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val) B x h j R a.memory,
        ∀ i (room:i<w.cols.length) (c:Fin r) (e:Fin s),
          NLAPolynomialDegree.readComplex f.memory (featureSlabSlot B (n-d) (r*s) h j.val) ((i*r+c.val)*s+e.val)=
          cellFeature x U h (sortedRankCell x h j) c e.val w.cols[i]:=by
  classical
  intro B E
  obtain ⟨b,go,hb,bas,limit,q,front,level,rank,dim,height,power,mem,idx,regs⟩:=begin_feature_traversal side a pc
  let a0:MachineState:={b with pc:=0}
  have fm:a0.memory=a.memory:=mem
  have ie(q:ℕ)(safe:beginFI q):a0.indices q=a.indices q:=idx q safe
  have e1:a0.indices 31=E:=by simpa only [E,B,scene.depth,scene.dimension,scene.rank,scene.length] using front
  have e2:a0.indices 192301=E:=by simpa only [E,B,scene.depth,scene.dimension,scene.rank,scene.length] using limit
  have family:FeatureFamily side x U s B E a0:=⟨bas,e2,by simpa only [scene.rank,scene.length] using q,
    (ie _ (by decide)).trans scene.dimension,(ie _ (by decide)).trans scene.length,(ie _ (by cases side <;> decide)).trans scene.rank,
    by rw [ie _ (by cases side <;> decide)];exact scene.nodeRoom,
    by rw [ie _ (by cases side <;> decide)];exact scene.matrixRoom,
    by intro i;rw [fm,ie _ (by cases side <;> decide)];exact scene.poles i,
    by intro i c;rw [fm,ie _ (by cases side <;> decide)];exact scene.matrix i c⟩
  have ptr:=ie (gramDirectoryPort side) (by cases side <;> decide)
  let book:@FeatureSnapshot n d p floor B start (T+1) r s B E side x U R a0:=
    ⟨family,le_rfl,Nat.le_add_right _ _,(ie _ (by decide)).trans scene.stride,(ie _ (by decide)).trans scene.startAddr,
     (ie _ (by decide)).trans scene.ht,(ie _ (by decide)).trans scene.leaves,
     fun h cap=>scene.levelBounds h (by omega),fun h cap=>fm.symm ▸ scene.tables h (by omega),
     fun h cap j=>ptr.symm ▸ scene.fits h (by omega) j,fun h cap j first=>by
       rw [ptr,fm];exact Classical.choice (scene.windows h (by omega) j first)⟩
  obtain ⟨u,f,run,hf,fee,out,read⟩:=fill_feature_slab book level rank (dim.trans scene.dimension)
    (height.trans (congrArg (·+1) scene.depth)) power e1
  have total:=feature_full_tariff book rad e1
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ hf,by omega,out.frontier,
    (out.ix _ (by decide) (by decide)).trans bas,(out.ix _ (by decide) (by decide)).trans e2,
    fun z lt=>(out.frozen z lt).trans (congrFun fm z),?_⟩
  intro h hl j first
  have below:h<T+1:=by omega
  let w:=book.record h below j first
  have swap:∃ u:PublishedWindow p floor (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val) B x h j R a.memory,u.cols=w.cols:=by
    let old:PublishedWindow p floor (descriptorAddress (a0.indices (gramDirectoryPort side)) (n-d) h j.val) B x h j R a.memory:=cachedWindowCopy w (book.fits h below j) (fun z _=>congrFun fm.symm z)
    obtain ⟨u,eq⟩:=feature_window_address old (congrArg (fun ptr=>descriptorAddress ptr (n-d) h j.val) ptr)
    exact ⟨u,eq.trans (cached_window_copy_cols w _ _)⟩
  obtain ⟨original,equal⟩:=swap
  refine ⟨original,?_⟩;intro i room c e
  have hit:=read h below j first i (by simpa only [equal] using room) c e
  change NLAPolynomialDegree.readComplex f.memory _ _=cellFeature x U h (sortedRankCell x h j) c e.val original.cols[i]
  simpa only [equal,w] using hit
end NLARootBatch.MomentGeometry
end
