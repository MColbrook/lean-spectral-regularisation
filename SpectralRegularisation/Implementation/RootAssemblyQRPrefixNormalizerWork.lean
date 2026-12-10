module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyQRBiorthogonalColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProduct

/-- The live prefix alone supplies every previous-column premise. The
potential normalization scalar occurs after the residual inequalities. -/
theorem prefix_normalizer {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n))
    (dual:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a₁ a₂:EuclideanSpace ℂ (Fin k)) (y₁ y₂:EuclideanSpace ℂ (Fin n))
    (biorth:∀ i l,dual i (x l)=if i=l then 1 else 0) (ordered:∀ i j:Fin n,i<j → b j≤b i)
    (dual_bound:∀ i,‖dual i‖≤((2^(b i):ℕ):ℝ)) (old:QRPrefix next.le x b A R):
    let j:Fin n:=⟨k,next⟩
    let Q:=columnMap A
    let s:=columnAccuracy (b j)
    let u:=x j-y₁-y₂
    (2*n)^4≤2^(b j) → ‖x j‖≤2 → ‖a₁-(Q†) (x j)‖≤s^20 → ‖y₁-Q a₁‖≤s^20 →
    ‖a₂-(Q†) (x j-y₁)‖≤s^20 → ‖y₂-Q a₂‖≤s^20 →
    (4/5:ℝ)*s≤‖u‖ ∧ ‖u‖≤4 ∧
    ∀ d:ℝ,‖u‖≤d → d≤(1+s^10)*‖u‖ →
      QRPrefix next x b (extendColumns A ((d:ℂ)⁻¹ • u)) (extendTriangular R (a₁+a₂) d):=by
  intro j Q s u budget xc aa yy ab yz
  have ⟨previous,columns⟩:=prefix_source_hypotheses next x b A R old
  have member:=previous_reconstructed_span Q R _ old.upper old.diagonal columns (a₁+a₂)
  have away:=rounded_residual_from_products x (prefixSource x A R) dual b j Q a₁ a₂ y₁ y₂
    biorth (fun i h=>ordered i j h) dual_bound previous budget member yy yz
  let tol:Fin k→ℝ:=fun i=>(columnAccuracy (b (coefficientIndex next.le i)))^2
  have order:∀ i:Fin k,tol i≤s^2:=previous_tolerance_order next b ordered
  have gram:=gram_bound_of_entries A (sq_nonneg s) (fun i l il=>(old.gram i l il).trans (order l))
  have hk:(k:ℝ)≤n:=by exact_mod_cast next.le
  have eg:=gram.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg s))
  have hn:1≤n:=by omega
  have upperExact:‖u‖≤(1+s^10)*‖u‖:=by
    have h:=mul_nonneg (by positivity:0≤s^10) (norm_nonneg u)
    nlinarith only [h]
  obtain ⟨_,_,_,cap,_⟩:=two_pass_normalized_column Q (x j) a₁ a₂ y₁ y₂ n (b j) hn budget ‖u‖
    eg xc aa yy ab yz away le_rfl upperExact
  refine ⟨away,cap.le,?_⟩
  intro d dl du
  obtain ⟨pos,allGram,recon⟩:=append_two_pass hn next.le A (x j) y₁ y₂ a₁ a₂ (b j) budget tol d order old.gram
    xc aa yy ab yz away dl du
  apply grow_qr_prefix next x b A R ((d:ℂ)⁻¹ • u) (a₁+a₂) d old pos allGram
  unfold rebuiltColumn
  rw [new_reconstruction_vector]
  exact recon
end NLARootMixedQR
end
