module

public import SpectralRegularisation.Implementation.RootAssemblyQRTriangularSpanWork
public import SpectralRegularisation.Implementation.RootAssemblyQRLinkedSubtractedResidualWork
public import SpectralRegularisation.Implementation.RootAssemblyQRMatrixColumnStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix ContinuousLinearMap
open scoped InnerProduct Matrix.Norms.L2Operator
/-- A complete analytic induction step. Biorthogonality, the actual previous
triangular reconstruction, and the actual two subtraction errors establish
the residual lower bound internally. -/
theorem biorthogonal_matrix_column {n k:ℕ} (j:Fin n) (hk:k≤n)
    (x x':Fin n→EuclideanSpace ℂ (Fin n)) (dual:Fin n→EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)
    (b:Fin n→ℕ) (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (a₁ a₂:EuclideanSpace ℂ (Fin k)) (y₁ y₂:EuclideanSpace ℂ (Fin n)) (tol:Fin k→ℝ) (d:ℝ)
    (biorth:∀ i l,dual i (x l)=if i=l then 1 else 0) (descending:∀ i,i < j → b j≤b i)
    (dual_bound:∀ i,‖dual i‖≤((2^(b i):ℕ):ℝ))
    (previous:∀ i,i < j → ‖x' i-x i‖≤1/(((2^(b i):ℕ):ℝ))^8)
    (upper:R.IsUpperTriangular) (diag:∀ i:Fin k,R i i≠0)
    (columns:∀ i:Fin k,columnMap A (Matrix.toEuclideanCLM (𝕜:=ℂ) R (EuclideanSpace.basisFun (Fin k) ℂ i))∈
      x' '' {l:Fin n | l < j}) (budget:(2*n)^4≤2^(b j)):
    let Q:=columnMap A
    let s:=((2:ℝ)^(b j))⁻¹
    let u:=x j-y₁-y₂
    let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
    let B:=extendColumns A q
    (∀ i:Fin k,tol i≤s^2) → (∀ i l:Fin k,i≤l → ‖(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i l‖≤tol l) →
    ‖x j‖≤2 → ‖a₁-(Q†) (x j)‖≤s^20 → ‖y₁-Q a₁‖≤s^20 →
    ‖a₂-(Q†) (x j-y₁)‖≤s^20 → ‖y₂-Q a₂‖≤s^20 → ‖u‖≤d → d≤(1+s^10)*‖u‖ →
    (4/5:ℝ)*s≤‖u‖ ∧ 0<d ∧ (∀ i l:Fin (k+1),i≤l →
      ‖(Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i l‖≤Fin.snoc (α:=fun _:Fin (k+1)=>ℝ) tol (s^2) l) ∧
    ‖Q (a₁+a₂)+(d:ℂ) • q-x j‖≤s^8:=by
  intro Q s u q B order gram xc aa yy ab yz dl du
  have member:=previous_reconstructed_span Q R _ upper diag columns (a₁+a₂)
  have away:=rounded_residual_from_products x x' dual b j Q a₁ a₂ y₁ y₂ biorth descending dual_bound previous budget member yy yz
  have hn:1≤n:=by have hj:=j.isLt;omega
  exact ⟨away,append_two_pass hn hk A (x j) y₁ y₂ a₁ a₂ (b j) budget tol d order gram xc aa yy ab yz away dl du⟩
end NLARootMixedQR
end
