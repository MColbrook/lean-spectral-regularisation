module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedFeatureBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGlobalQuadraticErrorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTransformedCellTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
open NLALocalIterationMixedMomentContraction

/-- The common ordinal table may use any bijective enumeration of the fixed slots.
Inactive entries of the feature matrix, including an absent singleton, are zero. -/
theorem padded_moment_quadratic {n d k r τ m:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ)
    (P:ℝ) (n1:1≤n) (pos:0<P) (rr:r≤n)
    (pol:∀ i,‖x i‖≤2) (zr:‖z‖≤2) (sep:∀ i j:Fin d,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (ub:∀ i a,‖U i a‖≤2) (cb:∀ a,‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P)
    (low:∀ i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (order:Fin m ≃ FeatureIndex (τ+14) r (taylorDepth τ n)) (R:Fin k→Fin d→ℂ) (M:Fin m→Fin m→ℂ)
    (entries:∀ j l,‖M j l-gramMoment R (fun i f=>featureVector x U z (order f) i) j l‖≤
      128*(n:ℝ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹):
    (∀ i f,‖featureVector x U z (order f) i‖≤2) ∧
    |(quadraticForm M (fun f=>featureWeight x U c z (order f))).re -
      vectorSquare (fun t=>∑ i:Fin d,R t i*expandedCoordinate x U c z (τ+14) (taylorDepth τ n) i)|<P^2/1000:=by
  classical
  let F:=fun (i:Fin d)(f:Fin m)=>featureVector x U z (order f) i
  let a:=fun (f:Fin m)=>featureWeight x U c z (order f)
  have sz:m≤2^14*n*(taylorDepth τ n+1)*(τ+14+1):=by
    have card:=Fintype.card_congr order
    simp only [Fintype.card_fin] at card
    rw [card];exact padded_feature_size n r (taylorDepth τ n) τ rr n1
  have component(i:Fin d):(∑ f:Fin m,F i f*a f)=expandedCoordinate x U c z (τ+14) (taylorDepth τ n) i:=by
    calc
      _=∑ f:FeatureIndex (τ+14) r (taylorDepth τ n),featureVector x U z f i*featureWeight x U c z f:=
        order.sum_comp _
      _=_:=padded_feature_synthesis x U c z i pol zr sep
  have ev:synthesizedVector R F a=(fun t=>∑ i:Fin d,R t i*expandedCoordinate x U c z (τ+14) (taylorDepth τ n) i):=by
    funext t;unfold synthesizedVector transformedFeature
    simp only [Finset.sum_mul];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,component]
  refine ⟨fun i f=>feature_vector_bound x U z ub (order f) i,?_⟩
  have est:=manuscript_quadratic_error R F M a P pos sz
    (fun f=>feature_weight_bound x U c z P pos.le n1 sep cb low (order f)) entries
  rw [ev] at est
  exact est
end NLARootBatch.MomentGeometry
end
