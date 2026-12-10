module

public import SpectralRegularisation.Implementation.RootAssemblyMomentFeaturesThroughProductsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteProductLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
open scoped BigOperators
theorem features_and_product_layout {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{a:MachineState}(bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R a)
    (lev:a.indices 190345=0)(row:a.indices 190521=0)(dim:a.indices 190522=n-d)(levels:a.indices 190524=T+1)
    (one:a.registers 190368=1)(front:a.indices 31=E)(endp:E=B+featureSlabSize T (n-d) (r*s))
    (ctl:ProductCacheControls n d p start a)(norm:∀i,‖x i‖≤2)(unit:∀c,(∑i:Fin (n-d),Complex.normSq (U i c))≤1):
    ∃ t f g,execute (featuresThroughProducts side) t {a with pc:=0}=some f ∧ Halted (featuresThroughProducts side) f ∧
      t≤(∑h∈Finset.range (T+1),((∑j∈Finset.range (n-d),(featureRankBill x top r s h j+2))+9))+
        (T+1)*(pricedProductLevel (n-d) (r*s) (T+1) E (momentPackingBits n p)+9)+27 ∧
      f.indices 31=productSlabEnd E (n-d) (r*s) (T+1) ∧ (∀z,z<E → f.memory z=g.memory z) ∧
      ProductLayout E B (n-d) (r*s) (T+1) f ∧ FeaturePrefix bk (T+1) 0 g ∧ ∀h (hl:h<T+1) (j:Fin (n-d))(first:FirstCellRank x h j),
      ComputedColumns p floor (descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j.val)
        E (r*s) h (r*s) j (bk.record h hl j first)
        (fun beta i=>NLAPolynomialDegree.readComplex g.memory (featureSlabSlot B (n-d) (r*s) h j.val) (i*(r*s)+beta)) f:=by
  obtain ⟨t,g,ex,hg,cost,ran,_⟩:=fill_feature_slab bk lev row dim levels one front
  obtain ⟨u,res,hu,layout,ctrl,cap,mem,dir,ul,ur,us,ut,power⟩:=reserve_after_features bk ran endp ctl
  let built:=feature_cache_from_executed_slab bk ran (f:=u) mem cap.ge endp dir norm unit
  obtain ⟨v,f,go,hf,paid,topF,preserved,all⟩:=priced_all_feature_products built layout ctrl ul ur us ut power cap.le
  let c:=relocateState (fillFeatureSlab side).length u
  have init:=execute_sequence _ _ _ _ _ _ _ ex hg res
  have hc:Halted (sequenceProgram (fillFeatureSlab side) reserveProductGrid) c:=halted_sequence _ _ _ hu
  let last:=relocateState (sequenceProgram (fillFeatureSlab side) reserveProductGrid).length f
  have pl:=complete_product_layout (side:=side) layout go
  have ql:ProductLayout E B (n-d) (r*s) (T+1) last:=⟨pl.start,pl.stride,pl.dim,pl.width,pl.Fstart,pl.Fwidth,pl.endAddress,pl.staticData⟩
  refine ⟨_,last,g,execute_sequence _ _ _ _ _ _ _ init hc go,halted_sequence _ _ _ hf,?_,topF,?_,ql,ran,?_⟩
  · change t+1+20+1+v≤_;omega
  · intro z low;exact (preserved z (cap.symm ▸ low)).trans (congrFun mem z)
  · intro h hl j first
    have here:=all h hl j first
    refine ⟨?_,here.live⟩
    intro beta hb i hi
    have value:=here.values beta hb i hi
    change ‖NLAPolynomialDegree.readComplex f.memory (slotOutput E (n-d) (r*s) h j.val beta
        (bk.record h hl j first).rows.length (bk.record h hl j first).cols.length) i-
        (4:ℂ)*(∑z∈Finset.range (bk.record h hl j first).cols.length,
        (⟨(bk.record h hl j first).M false i z,(bk.record h hl j first).M true i z⟩:ℂ)*
        NLAPolynomialDegree.readComplex u.memory (featureSlabSlot B (n-d) (r*s) h j.val) (z*(r*s)+beta))‖≤_ at value
    rw [mem] at value;exact value
end NLARootBatch.MomentConstruction
end
