module

public import SpectralRegularisation.Implementation.RootSeedNormalizationEnvelopeWork

@[expose] public section

/-! Euclidean bounds for separate right-column/dual-row scaling. The
actual normalization producer supplies the word identities and windows.
Accepted operator/Frobenius and rectangular row/column bridges are reused;
there is no new matrix norm instance, numerical oracle or execution claim. -/
noncomputable section
set_option autoImplicit false
namespace NLARootColumnScaleBounds
open DeterministicSpectralRegularisation Matrix WithLp NLAMatrixVectorNormBridge
open NLARootSeedTriangularSubstitutionBounds NLARootSeedNormalizationEnvelope
open scoped BigOperators Matrix.Norms.L2Operator

theorem column_norm_le {n : ℕ} (X : CMatrix n) (j : Fin n) :
    ‖(toLp 2 (fun i=>X i j) : EuclideanSpace ℂ (Fin n))‖ ≤ ‖X‖ := by
  have h := matrix_column_norm_le X j
  rw [column_operator_norm_eq_euclidean] at h
  exact h

theorem row_norm_le {n : ℕ} (Y : CMatrix n) (i : Fin n) :
    ‖(toLp 2 (fun j=>Y i j) : EuclideanSpace ℂ (Fin n))‖ ≤ ‖Y‖ := by
  have h := matrix_row_norm_le Y i
  rw [row_operator_norm_eq_euclidean] at h
  exact h

theorem normalized_right_square {n : ℕ} (X : CMatrix n)
    (hColumns : ∀ j : Fin n,‖(toLp 2 (fun i=>X i j) : EuclideanSpace ℂ (Fin n))‖ ≤ 1) :
    ‖X‖^2 ≤ (n:ℝ) := by
  have hColumn (j : Fin n) : ∑ i : Fin n,‖X i j‖^2 ≤ (1:ℝ) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hColumns j) 2
    simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,one_pow] using h
  apply (operatorNorm_square_le_frobeniusSquared X).trans
  unfold frobeniusSquared
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>hColumn j)

theorem scaled_dual_square {n : ℕ} (X Y Ynew : CMatrix n) (factor : Fin n → ℝ)
    (hf : ∀ i,0 ≤ factor i)
    (hFactor : ∀ i,factor i ≤ (9/8:ℝ)*‖(toLp 2 (fun j=>X j i) : EuclideanSpace ℂ (Fin n))‖)
    (hWords : ∀ i j,Ynew i j=(factor i:ℂ)*Y i j) :
    ‖Ynew‖^2 ≤ (9/8:ℝ)^2*(n:ℝ)*(‖X‖*‖Y‖)^2 := by
  have hRow (i : Fin n) : ∑ j : Fin n,‖Ynew i j‖^2 ≤ (9/8:ℝ)^2*‖X‖^2*‖Y‖^2 := by
    have hF : factor i ≤ (9/8:ℝ)*‖X‖ := (hFactor i).trans
      (mul_le_mul_of_nonneg_left (column_norm_le X i) (by norm_num))
    have hFSq := pow_le_pow_left₀ (hf i) hF 2
    have hYSq : (∑ j : Fin n,‖Y i j‖^2) ≤ ‖Y‖^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (row_norm_le Y i) 2
      simpa only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
    calc
      _=(factor i)^2*(∑ j : Fin n,‖Y i j‖^2) := by
        simp only [hWords,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        rw [Finset.mul_sum]
      _≤((9/8:ℝ)*‖X‖)^2*‖Y‖^2 :=
        mul_le_mul hFSq hYSq (by positivity) (sq_nonneg _)
      _=(9/8:ℝ)^2*‖X‖^2*‖Y‖^2 := by ring
  have hFrob : frobeniusSquared Ynew ≤ (n:ℝ)*((9/8:ℝ)^2*‖X‖^2*‖Y‖^2) := by
    simpa only [frobeniusSquared,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hRow i)
  exact (operatorNorm_square_le_frobeniusSquared Ynew).trans
    (hFrob.trans_eq (by ring))

theorem scaled_basis_caps {n : ℕ} (hn : 1 ≤ n) (X Y Xnew Ynew : CMatrix n) (factor : Fin n → ℝ)
    (hf : ∀ i,0 ≤ factor i)
    (hFactor : ∀ i,factor i ≤ (9/8:ℝ)*‖(toLp 2 (fun j=>X j i) : EuclideanSpace ℂ (Fin n))‖)
    (hWords : ∀ i j,Ynew i j=(factor i:ℂ)*Y i j)
    (hColumns : ∀ j : Fin n,‖(toLp 2 (fun i=>Xnew i j) : EuclideanSpace ℂ (Fin n))‖ ≤ 1) :
    ‖Xnew‖*‖Ynew‖ ≤ (9/8:ℝ)*(n:ℝ)*(‖X‖*‖Y‖) ∧
      ‖Xnew‖ ≤ (n:ℝ) ∧ ‖Ynew‖ ≤ (2*(n:ℝ))*(‖X‖*‖Y‖) := by
  have hX := normalized_right_square Xnew hColumns
  have hY := scaled_dual_square X Y Ynew factor hf hFactor hWords
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hNN : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hN]
  have hProduct : ‖Xnew‖*‖Ynew‖ ≤ (9/8:ℝ)*(n:ℝ)*(‖X‖*‖Y‖) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have h := mul_le_mul hX hY (sq_nonneg _) hN0
    convert h using 1 <;> ring
  have hRight : ‖Xnew‖ ≤ (n:ℝ) :=
    (sq_le_sq₀ (norm_nonneg _) hN0).mp (hX.trans hNN)
  have hCoefficient : (9/8:ℝ)^2*(n:ℝ) ≤ (2*(n:ℝ))^2 := by nlinarith only [hN]
  have hDual : ‖Ynew‖ ≤ (2*(n:ℝ))*(‖X‖*‖Y‖) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _≤(9/8:ℝ)^2*(n:ℝ)*(‖X‖*‖Y‖)^2 := hY
      _≤(2*(n:ℝ))^2*(‖X‖*‖Y‖)^2 := mul_le_mul_of_nonneg_right hCoefficient (sq_nonneg _)
      _=((2*(n:ℝ))*(‖X‖*‖Y‖))^2 := (mul_pow _ _ _).symm
  exact ⟨hProduct,hRight,hDual⟩

theorem same_original_H_caps {n : ℕ} (hn : 2 ≤ n) (L : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (X Y Xnew Ynew : CMatrix n) (factor : Fin n → ℝ)
    (hf : ∀ i,0 ≤ factor i)
    (hFactor : ∀ i,factor i ≤ (9/8:ℝ)*‖(toLp 2 (fun j=>X j i) : EuclideanSpace ℂ (Fin n))‖)
    (hWords : ∀ i j,Ynew i j=(factor i:ℂ)*Y i j)
    (hColumns : ∀ j : Fin n,‖(toLp 2 (fun i=>Xnew i j) : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hRaw : ‖X‖*‖Y‖ ≤ (51/50:ℝ)*scale n 4 (delta/(8*(n:ℝ)))^(4*n+1)) :
    ‖Xnew‖*‖Ynew‖ ≤ (2:ℝ)^((256*n*L)^8) ∧
      ‖Xnew‖ ≤ (2:ℝ)^((256*n*L)^8) ∧ ‖Ynew‖ ≤ (2:ℝ)^((256*n*L)^8) := by
  obtain ⟨hp,hx,hy⟩ := scaled_basis_caps (by omega) X Y Xnew Ynew factor hf hFactor hWords hColumns
  have hN0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hCommon : (2*(n:ℝ))*(‖X‖*‖Y‖) ≤ (2:ℝ)^((256*n*L)^8) :=
    (mul_le_mul_of_nonneg_left hRaw (by positivity)).trans (scaled_condition_cap n L delta hn hd hu hCover)
  have hEnvelope := NLARootSeedInitialEnvelope.dyadic_envelope n L delta hn hd hu hCover
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hDim : (n:ℝ) ≤ (n:ℝ)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hN (by decide : 1 ≤ 4)
  refine ⟨?_,hx.trans (hDim.trans hEnvelope.2.1),hy.trans hCommon⟩
  exact hp.trans ((mul_le_mul_of_nonneg_right
    (by nlinarith only [hN0] : (9/8:ℝ)*(n:ℝ) ≤ 2*(n:ℝ))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hCommon)

end NLARootColumnScaleBounds
end
