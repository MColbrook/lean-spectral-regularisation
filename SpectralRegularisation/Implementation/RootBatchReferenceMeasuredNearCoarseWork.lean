module

public import SpectralRegularisation.Implementation.RootBatchReferenceNearColumnIdentityWork
public import SpectralRegularisation.Implementation.RootBatchMomentSingletonScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def measuredNearCoarse:=sequenceProgram setSingletonProductScale allSingletonProducts
def trueNearAddress(A D W k q h i b label:ℕ):ℕ:=A+2*((W+label)*D+((h*k+i)*q+b))
def trueNearValue {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)
    (h:ℕ)(i j:Fin k)(b:Fin (r*s)):ℂ:=∑v,G j v*sourceTaylorFeature x U h i b v
theorem measured_near_coarse {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(live:AtlasCurrent a g)(pc:g.pc=0)(hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i):
    let k:=n-d
    let q:=r*s
    let I:=bk.record h hl i first
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let A:=a.indices 192100
    let D:=a.indices 192101
    let W:=a.indices 192104
    NearCoarsePorts g k q h i.val E I.rows.length I.cols.length I.rowPtr →
    ∃ t f,execute measuredNearCoarse t g=some f ∧ Halted measuredNearCoarse f ∧
      t≤q*(I.rows.length*(58+11*Nat.clog 2 (k+1))+8)+5 ∧ f.indices 31=g.indices 31 ∧
      (∀z,singletonBetaIndexPrivate (some z)=false → f.indices z=g.indices z) ∧
      (∀z,z<A → f.memory z=g.memory z) ∧
      (∀z,(∀b:Fin q,∀j:Fin I.rows.length,z≠trueNearAddress A D W k q h i.val b.val (I.rows.get j).val ∧
          z≠trueNearAddress A D W k q h i.val b.val (I.rows.get j).val+1) → f.memory z=g.memory z) ∧
      ∀b:Fin q,∀j:Fin k,j∈I.rows → ‖NLAPolynomialDegree.readComplex f.memory (trueNearAddress A D W k q h i.val b.val j.val) 0-
        trueNearValue x U G h i j b‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro k q I G A D W ports
  obtain ⟨set,hs,eight,indices,memory⟩:=set_singleton_product_scale g pc
  let c:MachineState:={afterSingletonProductScale g with pc:=0}
  let F:=fun b j:ℕ=>NLAPolynomialDegree.readComplex feat.memory (featureSlabSlot B k q h i.val) (j*q+b)
  have ci:c.indices=g.indices:=indices
  have cm:c.memory=g.memory:=memory
  have pi:NearCoarsePorts c k q h i.val E I.rows.length I.cols.length I.rowPtr:=
    ⟨ports.dimension,ports.width,ports.level,ports.rank,ports.start,ports.stride,ports.rowCount,ports.colCount,ports.rowList⟩
  have ca:c.indices 192100=A:=(congrFun ci _).trans (live.ix _ (by decide +kernel))
  have cd:c.indices 192101=D:=(congrFun ci _).trans (live.ix _ (by decide +kernel))
  have cw:c.indices 192104=W:=(congrFun ci _).trans (live.ix _ (by decide +kernel))
  have col:singletonCoarseFeatureBase c=(h*k+i.val)*q:=by simp only [singletonCoarseFeatureBase,pi.level,pi.rank,pi.dimension,pi.width]
  have seedRam(z:ℕ)(lo:z<top):old.memory z=seed.memory z:=(ctx.frozen z (lo.trans_le ctx.topOld)).symm.trans (ctx.sourceWords z lo)
  have frozen(z:ℕ)(lo:z<old.indices 31):c.memory z=old.memory z:=(congrFun cm z).trans ((live.freeze z (lo.trans_le ctx.oldLive)).trans (ctx.frozen z lo))
  have fWord(b:Fin q)(j:Fin I.cols.length):F b.val j.val=sourceTaylorFeature x U h i b (I.cols.get j):=coarse_feature_at ctx hl i first b j
  have bounded(b:ℕ)(hb:b<q)(j:Fin I.cols.length):‖F b j.val‖≤2:=by
    rw [fWord ⟨b,hb⟩ j];exact (source_feature_unit x U h (sortedRankCell x h i) (splitTaylor (⟨b,hb⟩:Fin (r*s))).1
      (splitTaylor (⟨b,hb⟩:Fin (r*s))).2.val _ (ctx.unit _)).trans (by norm_num)
  obtain ⟨t,f,go,hf,fee,book,front,close⟩:=near_atlas_from_computed_columns I F old c rfl
    (ctx.products h hl i first) ctx.topOld seedRam pi (ca.symm ▸ ctx.oldLive) frozen (cd.symm ▸ ctx.positive)
    (by rw [col,cd];exact atlas_coarse_fits hl i.isLt ctx.capacity) eight bounded
  have addr(b j:ℕ):singletonBetaMomentAddress c b j=trueNearAddress A D W k q h i.val b j:=by
    simp only [singletonBetaMomentAddress,trueNearAddress,ca,cw,cd,col]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ set hs go,halted_sequence _ _ _ hf,?_,
    front.trans (congrFun ci _),fun z k'=>(book.indices z k').trans (congrFun ci z),
    fun z low=>(book.frozen z (ca.symm ▸ low)).trans (congrFun cm z),?_,?_⟩
  · change 1+1+t≤_;dsimp only [q,k];omega
  · intro z outside;apply Eq.trans _ (congrFun cm z);apply book.unchanged
    intro beta yes j;rw [addr];exact outside ⟨beta,yes⟩ j
  · intro beta j member;obtain ⟨pos,matchJ⟩:=List.mem_iff_get.mp member
    have value:=close beta beta.isLt pos
    have eq:=reindex_near_column_sum I (fun z=>F beta.val z.val) beta G (fWord beta) (I.rows.get pos)
    change ‖NLAPolynomialDegree.readComplex f.memory (trueNearAddress A D W k q h i.val beta.val j.val) 0-
      ∑v,G j v*sourceTaylorFeature x U h i beta v‖≤_
    rw [←matchJ,←eq,←addr];exact value
end NLARootBatch.MomentGeometry
end
