module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootSeedGramSchmidtReuseWork

@[expose] public section

/-! Euclidean operator-norm caps for an exactly orthogonal column basis.
The Gram identity is derived from column inner products. Its squared column
window 127/128..1 matches seven Newton precision bits. These statements do
not assert a physical Gram-Schmidt program or computed Gram certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramCondition
open DeterministicSpectralRegularisation Matrix WithLp
open scoped Matrix.Norms.L2Operator ComplexConjugate

def inverseGramMatrix {n : ℕ} (d : Fin n → ℝ) : CMatrix n :=
  Matrix.diagonal (fun i => ((d i : ℂ)⁻¹))

theorem gram_entry {n : ℕ} (U : CMatrix n) (i j : Fin n) :
    (Uᴴ*U) i j=
      inner ℂ (toLp 2 (fun r => U r i) : EuclideanSpace ℂ (Fin n))
        (toLp 2 (fun r => U r j) : EuclideanSpace ℂ (Fin n)) := by
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,PiLp.inner_apply,RCLike.inner_apply',mul_comm]

theorem gram_diagonal_of_orthogonal {n : ℕ} (U : CMatrix n)
    (horth : Pairwise (fun i j => inner ℂ
      (toLp 2 (fun r => U r i) : EuclideanSpace ℂ (Fin n))
      (toLp 2 (fun r => U r j) : EuclideanSpace ℂ (Fin n))=0)) :
    Uᴴ*U=Matrix.diagonal (fun i =>
      ((‖(toLp 2 (fun r => U r i) : EuclideanSpace ℂ (Fin n))‖^2 : ℝ):ℂ)) := by
  ext i j : 1
  rw [gram_entry]
  by_cases hij : i=j
  · subst j
    simp [Matrix.diagonal_apply,inner_self_eq_norm_sq_to_K]
  · simp [Matrix.diagonal_apply,hij,horth hij]

theorem inverseGram_left_inverse {n : ℕ} (U : CMatrix n) (d : Fin n → ℝ)
    (hGram : Uᴴ*U=Matrix.diagonal (fun i => (d i : ℂ))) (hd : ∀ i, 0 < d i) :
    (inverseGramMatrix d*Uᴴ)*U=1 := by
  rw [Matrix.mul_assoc,hGram]
  unfold inverseGramMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j : 1
  by_cases hij : i=j
  · subst j
    have hne : (d i : ℂ)≠0 := by exact_mod_cast (ne_of_gt (hd i))
    simp [Matrix.diagonal_apply,hne]
  · simp [Matrix.diagonal_apply,hij]

theorem unit_of_positive_gram {n : ℕ} (U : CMatrix n) (d : Fin n → ℝ)
    (hGram : Uᴴ*U=Matrix.diagonal (fun i => (d i : ℂ))) (hd : ∀ i, 0 < d i) :
    IsUnit U := by
  apply (Matrix.isUnit_iff_isUnit_det U).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he := congrArg Matrix.det (inverseGram_left_inverse U d hGram hd)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at he
  exact zero_ne_one he

theorem norm_le_one_of_gram {n : ℕ} (U : CMatrix n) (d : Fin n → ℝ)
    (hGram : Uᴴ*U=Matrix.diagonal (fun i => (d i : ℂ)))
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) : ‖U‖ ≤ 1 := by
  have hDiag : ‖(Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd i).1] using (hd i).2
  have hh : ‖U‖*‖U‖ ≤ 1 := by
    rw [←Matrix.l2_opNorm_conjTranspose_mul_self U,hGram]
    exact hDiag
  nlinarith [norm_nonneg U]

theorem inverseGram_norm_cap {n : ℕ} (d : Fin n → ℝ)
    (hd : ∀ i, (127/128:ℝ) ≤ d i) :
    ‖inverseGramMatrix d‖ ≤ 128/127 := by
  unfold inverseGramMatrix
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 128/127)).mpr
  intro i
  have hp : 0 < d i := lt_of_lt_of_le (by norm_num) (hd i)
  simp only [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have hh : (1:ℝ)/(d i) ≤ 1/(127/128) :=
    one_div_le_one_div_of_le (by norm_num) (hd i)
  norm_num at hh
  simpa only [one_div] using hh

theorem inverse_norm_cap {n : ℕ} (U W : CMatrix n) (d : Fin n → ℝ)
    (hGram : Uᴴ*U=Matrix.diagonal (fun i => (d i : ℂ)))
    (hd : ∀ i, (127/128:ℝ) ≤ d i ∧ d i ≤ 1) (hUW : U*W=1) :
    ‖W‖ ≤ 128/127 := by
  have hp : ∀ i, 0 < d i := fun i => lt_of_lt_of_le (by norm_num) (hd i).1
  have hleft := inverseGram_left_inverse U d hGram hp
  have hw : W=inverseGramMatrix d*Uᴴ := by
    calc
      W=1*W := (one_mul W).symm
      _=((inverseGramMatrix d*Uᴴ)*U)*W := by rw [hleft]
      _=(inverseGramMatrix d*Uᴴ)*(U*W) := by rw [Matrix.mul_assoc]
      _=inverseGramMatrix d*Uᴴ := by rw [hUW,mul_one]
  have hU : ‖U‖ ≤ 1 :=
    norm_le_one_of_gram U d hGram (fun i => ⟨(hp i).le,(hd i).2⟩)
  have hUH : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU
  rw [hw]
  calc
    _ ≤ ‖inverseGramMatrix d‖*‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (128/127)*1 := mul_le_mul
      (inverseGram_norm_cap d (fun i => (hd i).1)) hUH (norm_nonneg _) (by norm_num)
    _ = 128/127 := by ring

theorem condition_cap {n : ℕ} (U W : CMatrix n) (d : Fin n → ℝ)
    (hGram : Uᴴ*U=Matrix.diagonal (fun i => (d i : ℂ)))
    (hd : ∀ i, (127/128:ℝ) ≤ d i ∧ d i ≤ 1) (hUW : U*W=1) :
    ‖U‖*‖W‖ ≤ 100/99 := by
  have hp : ∀ i, 0 ≤ d i := fun i => (show (0:ℝ) ≤ 127/128 by norm_num).trans (hd i).1
  calc
    _ ≤ 1*(128/127) := mul_le_mul
      (norm_le_one_of_gram U d hGram (fun i => ⟨hp i,(hd i).2⟩))
      (inverse_norm_cap U W d hGram hd hUW) (norm_nonneg _) (by norm_num)
    _ ≤ 100/99 := by norm_num

end NLARootSeedGramCondition
end
