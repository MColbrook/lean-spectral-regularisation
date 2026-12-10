module

public import SpectralRegularisation.Implementation.RootSeedGramConditionWork

@[expose] public section

/-! Column matrices, explicit duals and Euclidean condition bounds.
All operations are exact complex matrix algebra. No matrix or vector
construction by a RAM program is asserted in these lemmas. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramMatrices
open DeterministicSpectralRegularisation Matrix WithLp
open scoped Matrix.Norms.L2Operator ComplexConjugate BigOperators

def columns {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n)) : CMatrix n :=
  fun i j => u j i

def dual {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n)) : CMatrix n :=
  NLARootSeedGramCondition.inverseGramMatrix (fun i => ‖u i‖^2)*(columns u)ᴴ

def conjugated {n : ℕ} (H : CMatrix n) (u : Fin n → EuclideanSpace ℂ (Fin n)) :
    CMatrix n := dual u*H*columns u

theorem columns_column {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    (toLp 2 (fun r => columns u r j) : EuclideanSpace ℂ (Fin n))=u j := rfl

theorem columns_gram {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0)) :
    (columns u)ᴴ*columns u=Matrix.diagonal (fun i => ((‖u i‖^2 : ℝ):ℂ)) := by
  have ho : Pairwise (fun i j => inner ℂ
      (toLp 2 (fun r => columns u r i) : EuclideanSpace ℂ (Fin n))
      (toLp 2 (fun r => columns u r j) : EuclideanSpace ℂ (Fin n))=0) := by
    simpa only [columns_column] using horth
  simpa only [columns_column] using
    NLARootSeedGramCondition.gram_diagonal_of_orthogonal (columns u) ho

theorem dual_mul_columns {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hp : ∀ i, 0 < ‖u i‖^2) : dual u*columns u=1 :=
  NLARootSeedGramCondition.inverseGram_left_inverse (columns u) _
    (columns_gram u horth) hp

theorem columns_mul_dual {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hp : ∀ i, 0 < ‖u i‖^2) : columns u*dual u=1 :=
  (mul_eq_one_comm).mp (dual_mul_columns u horth hp)

theorem columns_norm_le_one {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hd : ∀ i, ‖u i‖^2 ≤ 1) : ‖columns u‖ ≤ 1 :=
  NLARootSeedGramCondition.norm_le_one_of_gram (columns u) _
    (columns_gram u horth) (fun i => ⟨sq_nonneg _,hd i⟩)

theorem dual_norm_cap {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hd : ∀ i, (127/128:ℝ) ≤ ‖u i‖^2 ∧ ‖u i‖^2 ≤ 1) : ‖dual u‖ ≤ 128/127 := by
  have hp : ∀ i, 0 < ‖u i‖^2 := fun i => lt_of_lt_of_le (by norm_num) (hd i).1
  exact NLARootSeedGramCondition.inverse_norm_cap (columns u) (dual u) _
    (columns_gram u horth) hd (columns_mul_dual u horth hp)

theorem basis_condition_cap {n : ℕ} (u : Fin n → EuclideanSpace ℂ (Fin n))
    (horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0))
    (hd : ∀ i, (127/128:ℝ) ≤ ‖u i‖^2 ∧ ‖u i‖^2 ≤ 1) :
    ‖columns u‖*‖dual u‖ ≤ 100/99 := by
  have hp : ∀ i, 0 < ‖u i‖^2 := fun i => lt_of_lt_of_le (by norm_num) (hd i).1
  exact NLARootSeedGramCondition.condition_cap (columns u) (dual u) _
    (columns_gram u horth) hd (columns_mul_dual u horth hp)

theorem cross_gram_entry {n : ℕ} (u v : Fin n → EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    ((columns u)ᴴ*columns v) i j=inner ℂ (u i) (v j) := by
  simp [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,PiLp.inner_apply,RCLike.inner_apply',mul_comm]

theorem mul_columns {n : ℕ} (H : CMatrix n) (u : Fin n → EuclideanSpace ℂ (Fin n)) :
    H*columns u=columns (fun j => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (u j)) := by
  ext i j : 1
  rfl

theorem conjugated_entry {n : ℕ} (H : CMatrix n)
    (u : Fin n → EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    conjugated H u i j=((‖u i‖^2 : ℝ):ℂ)⁻¹ *
      inner ℂ (u i) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (u j)) := by
  unfold conjugated dual NLARootSeedGramCondition.inverseGramMatrix
  rw [Matrix.mul_assoc,Matrix.mul_assoc,mul_columns]
  simp only [Matrix.diagonal_mul,cross_gram_entry]

end NLARootSeedGramMatrices
end
