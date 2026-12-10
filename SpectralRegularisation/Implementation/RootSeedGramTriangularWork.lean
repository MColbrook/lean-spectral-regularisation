module

public import SpectralRegularisation.Implementation.RootSeedGramMatricesWork
public import SpectralRegularisation.Implementation.RootSeedGramSchmidtActionWork

@[expose] public section

/-! Exact scaled Gram-Schmidt triangularization with the original diagonal.
The eigenvector equations, independence, nonzero scalars and actual norm
window remain explicit. This is matrix algebra, not a physical program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramTriangular
open DeterministicSpectralRegularisation Matrix WithLp
open NLARootSeedGramSchmidt NLARootSeedGramMatrices
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem scaledGram_upperTriangular {n : ℕ} (H : CMatrix n)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (nodes c : Fin n → ℂ)
    (he : ∀ i, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (f i)=nodes i • f i)
    (hc : ∀ i, c i ≠ 0) :
    Matrix.IsUpperTriangular (conjugated H (scaledGram f c)) := by
  intro i j hij
  rw [conjugated_entry]
  have hh := scaledGram_inner_action_below
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H).toLinearMap f nodes he c hc i j hij
  change inner ℂ (scaledGram f c i)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (scaledGram f c j))=0 at hh
  rw [hh,mul_zero]

theorem scaledGram_diagonal {n : ℕ} (H : CMatrix n)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (nodes c : Fin n → ℂ)
    (he : ∀ i, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (f i)=nodes i • f i)
    (hf : LinearIndependent ℂ f) (hc : ∀ i, c i ≠ 0) (i : Fin n) :
    conjugated H (scaledGram f c) i i=nodes i := by
  rw [conjugated_entry]
  have hh := scaledGram_inner_action_diagonal
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H).toLinearMap f nodes he c hc i
  change inner ℂ (scaledGram f c i)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (scaledGram f c i))=
        nodes i*((‖scaledGram f c i‖^2 : ℝ):ℂ) at hh
  rw [hh]
  have hp := scaledGram_norm_square_positive f c hf hc i
  have hn : ((‖scaledGram f c i‖^2 : ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hp)
  field_simp

theorem scaledGram_factorization {n : ℕ} (H : CMatrix n)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ)
    (hf : LinearIndependent ℂ f) (hc : ∀ i, c i ≠ 0) :
    H=columns (scaledGram f c)*conjugated H (scaledGram f c)*dual (scaledGram f c) := by
  let u := scaledGram f c
  have ho : Pairwise (fun i j => inner ℂ (u i) (u j)=0) :=
    fun i j hij => scaledGram_orthogonal f c i j hij
  have hp : ∀ i, 0 < ‖u i‖^2 := scaledGram_norm_square_positive f c hf hc
  have hu := columns_mul_dual u ho hp
  change H=columns u*(dual u*H*columns u)*dual u
  symm
  calc
    columns u*(dual u*H*columns u)*dual u=
        (columns u*dual u)*H*(columns u*dual u) := by simp only [Matrix.mul_assoc]
    _=H := by rw [hu,one_mul,mul_one]

theorem scaledGram_conjugated_norm {n : ℕ} (H : CMatrix n)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ)
    (hd : ∀ i, (127/128:ℝ) ≤ ‖scaledGram f c i‖^2 ∧ ‖scaledGram f c i‖^2 ≤ 1) :
    ‖conjugated H (scaledGram f c)‖ ≤ (100/99)*‖H‖ := by
  let u := scaledGram f c
  have ho : Pairwise (fun i j => inner ℂ (u i) (u j)=0) :=
    fun i j hij => scaledGram_orthogonal f c i j hij
  calc
    _ ≤ (‖dual u‖*‖H‖)*‖columns u‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _=(‖columns u‖*‖dual u‖)*‖H‖ := by ring
    _ ≤ (100/99)*‖H‖ :=
      mul_le_mul_of_nonneg_right (basis_condition_cap u ho hd) (norm_nonneg H)

theorem scaledGram_basis_certificate {n : ℕ} (H : CMatrix n)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (nodes c : Fin n → ℂ)
    (he : ∀ i, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (f i)=nodes i • f i)
    (hf : LinearIndependent ℂ f) (hc : ∀ i, c i ≠ 0)
    (hd : ∀ i, (127/128:ℝ) ≤ ‖scaledGram f c i‖^2 ∧ ‖scaledGram f c i‖^2 ≤ 1) :
    dual (scaledGram f c)*columns (scaledGram f c)=1 ∧
      columns (scaledGram f c)*dual (scaledGram f c)=1 ∧
      ‖columns (scaledGram f c)‖*‖dual (scaledGram f c)‖ ≤ 100/99 ∧
      Matrix.IsUpperTriangular (conjugated H (scaledGram f c)) ∧
      (∀ i, conjugated H (scaledGram f c) i i=nodes i) ∧
      H=columns (scaledGram f c)*conjugated H (scaledGram f c)*dual (scaledGram f c) := by
  have ho : Pairwise (fun i j => inner ℂ (scaledGram f c i) (scaledGram f c j)=0) :=
    fun i j hij => scaledGram_orthogonal f c i j hij
  have hp : ∀ i, 0 < ‖scaledGram f c i‖^2 := scaledGram_norm_square_positive f c hf hc
  exact ⟨dual_mul_columns _ ho hp,columns_mul_dual _ ho hp,
    basis_condition_cap _ ho hd,scaledGram_upperTriangular H f nodes c he hc,
    scaledGram_diagonal H f nodes c he hf hc,scaledGram_factorization H f c hf hc⟩

end NLARootSeedGramTriangular
end

