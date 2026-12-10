module

public import SpectralRegularisation.Implementation.RootBatchReferencePairFromComputedTablesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredFeatureSupportWork
public import SpectralRegularisation.Implementation.RootBatchMomentStoredPairErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

theorem certified_pair_operands {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) (col:Fin r)(ex:Fin s)(colB:Fin r)(exB:Fin s)
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ports:PairOperandPorts a (n-d) (r*s) h i.val g j.val (col.val*s+ex.val) (colB.val*s+exB.val) B E (bk.record h h0 i ic).cols.length
      (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr (bk.record g g0 j jc).colPtr (bk.record g g0 j jc).cols.length)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let I:=bk.record h h0 i ic
    let J:=bk.record g g0 j jc
    let F:=cellFeature x U g (sortedRankCell x g j) col ex.val
    let V:=cellFeature x U h (sortedRankCell x h i) colB exB.val
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃ (labels positions:ℕ→ℕ) (u v:ℕ→ℂ),
      PairMomentOperands a J.cols.length u v labels positions ∧ PairMomentSourceSafe a J.cols.length labels positions ∧
      (∀ z,z<J.cols.length → labels z<n-d ∧ positions z<n-d) ∧
      ‖(8:ℂ)*(∑ z∈Finset.range J.cols.length,star (u z)*v z)-(∑ y,∑ t,star (F y)*G y t*V t)‖≤128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹:=by
  classical
  intro I J F V G
  let β:=colB.val*s+exB.val
  have cap:=Nat.mul_le_mul_right s colB.isLt
  change (colB.val+1)*s≤r*s at cap
  rw [Nat.add_mul,Nat.one_mul] at cap
  have b0:β<r*s:=by dsimp [β];have:=exB.isLt;omega
  obtain ⟨pos,labels,positions,u,v,inj,rows,est,inputs,safe⟩:=pair_from_computed_tables bk hist last final same h0 g0
    i j ic jc col ex b0 depth rep active src ports cached previous current frozen
  let M:Fin J.cols.length→Fin I.cols.length→ℂ:=fun a b=>32*(⟨I.M false (pos a).val b.val,I.M true (pos a).val b.val⟩:ℂ)
  obtain ⟨fj,fu,fz⟩:=published_feature_support J U col ex.val (unit col)
  obtain ⟨ci,cu,cz⟩:=published_feature_support I U colB exB.val (unit colB)
  have eg:∀ a b,‖M a b-G (J.cols.get a) (I.cols.get b)‖≤2*((2:ℝ)^p)⁻¹:=by
    intro a b
    have fmatch:I.rows.get (pos a)=J.cols.get a:=rows a
    simpa only [M,G,←fmatch] using I.accuracy (pos a) b
  let C:=fun z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+β)
  have cb(z:Fin I.cols.length):C z.val=V (I.cols.get z):=by
    change NLAPolynomialDegree.readComplex _ _ (z.val*(r*s)+(colB.val*s+exB.val))=_
    rw [show z.val*(r*s)+(colB.val*s+exB.val)=(z.val*r+colB.val)*s+exB.val by ring]
    exact hist.computed h h0 i ic (Or.inl h0) z.val z.isLt colB exB
  have hard(a:Fin J.cols.length):‖v a.val-(∑ z,M a z*V (I.cols.get z))/8‖≤((2:ℝ)^p)⁻¹:=by
    let cell:=fun z:ℕ=>(⟨I.M false (pos a).val z,I.M true (pos a).val z⟩:ℂ)*C z
    have scale:(∑ z,M a z*V (I.cols.get z))/8=4*(∑ z∈Finset.range I.cols.length,cell z):=by
      rw [←Fin.sum_univ_eq_sum_range cell]
      have eq:(∑ z,M a z*V (I.cols.get z))=32*(∑ z:Fin I.cols.length,cell z.val):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [←cb z]
        dsimp only [M,cell]
        ring
      rw [eq];ring
    rw [scale]
    exact (est a).2.2.2.trans (moment_packing_error n p n1)
  refine ⟨labels,positions,u,v,inputs,safe,?_,?_⟩
  · intro z lt
    let w:Fin J.cols.length:=⟨z,lt⟩
    have e:=est w
    have rowCap:I.rows.length≤n-d:=by
      simpa only [Fintype.card_fin] using List.Nodup.length_le_card I.uniqueR
    exact ⟨e.1 ▸ (J.cols.get w).isLt,e.2.1 ▸ (pos w).isLt.trans_le rowCap⟩
  · exact natural_rectangular_moment_error J.cols.get I.cols.get fj ci F V u v (fun i j=>G i j)
      M ((2:ℝ)^p)⁻¹ (by positivity) fu cu fz cz (fun a=>(est a).2.2.1) eg hard
end NLARootBatch.MomentGeometry
end
