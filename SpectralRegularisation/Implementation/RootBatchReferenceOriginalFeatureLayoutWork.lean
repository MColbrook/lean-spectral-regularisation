module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFeatureSlabWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFeatureProductsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeaturesProductLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem original_feature_layout {n d p floor T start r s:ℕ} (side:Bool) (x:Fin (n-d)→ℂ)
    (U:Fin (n-d)→Fin r→ℂ) (R:ℕ→ℕ→ℂ) (a:MachineState) (pc:a.pc=0)
    (scene:@OriginalFeatureScene n d p floor T start r s side x U R a) (ctrl:ProductCacheControls n d p start a)
    (rad:∀ i,‖x i‖≤2) (unit:∀ c,(∑ i,Complex.normSq (U i c))≤1):
    let B:=a.indices 31
    let E:=B+featureSlabSize T (n-d) (r*s)
    ∃ (seed:MachineState) (book:@FeatureSnapshot n d p floor B start (T+1) r s B E side x U R seed)
       (t:ℕ) (f g:MachineState),execute (originalFeatureProducts side) t a=some f ∧ Halted (originalFeatureProducts side) f ∧
      t≤(T+1)*featureLevelFee (n-d) B r s+(T+1)*(pricedProductLevel (n-d) (r*s) (T+1) E (momentPackingBits n p)+9)+47 ∧
      seed.memory=a.memory ∧ seed.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side) ∧
      f.indices 31=productSlabEnd E (n-d) (r*s) (T+1) ∧ (∀ z,z<E → f.memory z=g.memory z) ∧
      ProductLayout E B (n-d) (r*s) (T+1) f ∧ FeaturePrefix book (T+1) 0 g ∧ ∀ h (hl:h<T+1) (j:Fin (n-d)) (first:FirstCellRank x h j),
        ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h j.val)
          E (r*s) h (r*s) j (book.record h hl j first)
          (fun beta i=>NLAPolynomialDegree.readComplex g.memory (featureSlabSlot B (n-d) (r*s) h j.val) (i*(r*s)+beta)) f:=by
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
  have ctl:ProductCacheControls n d p start a0:=
    ⟨(ie _ (by decide)).trans ctrl.dim,(ie _ (by decide)).trans ctrl.stride,(ie _ (by decide)).trans ctrl.startAddr,
    (ie _ (by decide)).trans ctrl.depth,(ie _ (by decide)).trans ctrl.leaves,(ie _ (by decide)).trans ctrl.bits,
    (regs _ (by decide)).trans ctrl.mesh,(regs _ (by decide)).trans ctrl.shift,(regs _ (by decide)).trans ctrl.radix⟩
  obtain ⟨u,f,g,run,hf,fee,out,memFG,layout,record,columns⟩:=features_and_product_layout book level rank (dim.trans scene.dimension)
    (height.trans (congrArg (·+1) scene.depth)) power e1 rfl ctl rad unit
  have total:=feature_full_tariff book rad e1
  let final:=relocateState (beginFeatureTraversal side).length f
  refine ⟨a0,book,_,final,g,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ hf,?_,fm,ptr,out,memFG,⟨layout.start,layout.stride,layout.dim,layout.width,layout.Fstart,layout.Fwidth,layout.endAddress,layout.staticData⟩,record,?_⟩
  · change 19+1+u≤_;omega
  · intro h hl j first
    have actual:=columns h hl j first
    exact ⟨actual.values,actual.live⟩
end NLARootBatch.MomentGeometry
end
