module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentAtlasInputsWork
public import SpectralRegularisation.Implementation.RootBatchMomentNearComputedColumnsWork
public import SpectralRegularisation.Implementation.RootBatchMomentSupportReindexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
def sourceTaylorFeature {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(h:ℕ)(i:Fin k)(y:Fin (r*s)):Fin k→ℂ:=
  cellFeature x U h (sortedRankCell x h i) (splitTaylor y).1 (splitTaylor y).2.val
theorem coarse_feature_at {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a){h:ℕ}(hl:h<T+1)(i:Fin (n-d))(first:FirstCellRank x h i)(y:Fin (r*s))
    (j:Fin (bk.record h hl i first).cols.length):
    NLAPolynomialDegree.readComplex feat.memory (featureSlabSlot B (n-d) (r*s) h i.val) (j.val*(r*s)+y.val)=
      sourceTaylorFeature x U h i y ((bk.record h hl i first).cols.get j):=by
  have hit:=ctx.featuresDone.computed h hl i first (Or.inl hl) j.val j.isLt (splitTaylor y).1 (splitTaylor y).2
  have position:(j.val*r+(splitTaylor y).1.val)*s+(splitTaylor y).2.val=j.val*(r*s)+y.val:=by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc,split_taylor_index]
  rw [position] at hit;exact hit
theorem reindex_near_column_sum {n d p floor ptr top h r s:ℕ}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{i:Fin (n-d)}{mem:ℕ→ℝ}(w:PublishedWindow p floor ptr top x h i R mem)
    (f:Fin w.cols.length→ℂ)(y:Fin (r*s))(G:Matrix (Fin (n-d)) (Fin (n-d)) ℂ)
    (words:∀z,f z=sourceTaylorFeature x U h i y (w.cols.get z))(j:Fin (n-d)):
    (∑z,G j (w.cols.get z)*f z)=∑v,G j v*sourceTaylorFeature x U h i y v:=by
  classical
  calc
    _=∑z,G j (w.cols.get z)*sourceTaylorFeature x U h i y (w.cols.get z):=by
      apply Finset.sum_congr rfl;intro z _;rw [words z]
    _=_:=by
      symm
      apply product_support_reindex w.cols.get (List.nodup_iff_injective_get.mp w.uniqueC)
      intro v absent
      have outside:v∉w.cols:=by
        intro yes
        obtain ⟨z,hz⟩:=List.mem_iff_get.mp yes
        exact absent z hz.symm
      have diff:sourceKey (cellWidth h) (x v)≠sortedRankCell x h i:=fun eq=>outside ((w.colKeys v).mpr eq)
      simp [sourceTaylorFeature,cellFeature,diff]
end NLARootBatch.MomentGeometry
end
