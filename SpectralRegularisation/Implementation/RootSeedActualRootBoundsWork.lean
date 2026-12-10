module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootChildNormalizationWork
public import SpectralRegularisation.Implementation.RootFactorErrorMergeWork
public import SpectralRegularisation.Implementation.RootStableResultWork
public import SpectralRegularisation.Implementation.RootDerivativeCandidatesWork

@[expose] public section

/-! Consequences of the actual recursive root solver's coefficient contract.
RootPost does not assert bounds on its returned nodes. We derive them here
before scaling back to the matrix polynomial. Reused results: the checked
coefficient homotopy cover, monic root factorization, exact circle
normalization and coefficient-L1 rescaling. No new root oracle is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedActualRootBounds
open Polynomial DeterministicSpectralRegularisation NLARootResidualCover
  NLARootConfiguration NLARootCircleNormalizationMath
open scoped BigOperators Matrix.Norms.L2Operator Classical

def seedBits (n L : ℕ) : ℕ := (256*n*(L+1))^8

theorem seedBits_ge (n L : ℕ) (hn : 0 < n) : 3*n+1 ≤ seedBits n L := by
  have hb : 4*n ≤ 256*n*(L+1) := by nlinarith
  have hp : 256*n*(L+1) ≤ (256*n*(L+1))^8 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ 256*n*(L+1)) (by decide : 1 ≤ 8))
  unfold seedBits
  omega

theorem requested_error_small (n bits : ℕ) (hn : 0 < n) (hbits : 3*n+1 ≤ bits) :
    (1/2:ℝ)^bits < ((2:ℝ)^n)⁻¹ := by
  have hnb : n < bits := by omega
  calc
    _ = ((2:ℝ)^bits)⁻¹ := by rw [one_div,inv_pow]
    _ < _ := (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hnb)

theorem quarter_cover_power (n bits : ℕ) (hbits : 3*n ≤ bits) :
    (2:ℝ)^n*(1/2:ℝ)^bits ≤ (1/4:ℝ)^n := by
  have he := NLARootStableResult.half_pow_antitone (3*n) bits hbits
  calc
    _ ≤ (2:ℝ)^n*(1/2:ℝ)^(3*n) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (1/4:ℝ)^n := by rw [pow_mul,←mul_pow]; norm_num

theorem coefficient_error_nodes_norm (n bits : ℕ) (hn : 0 < n)
    (hbits : 3*n+1 ≤ bits) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hu : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (values : Fin n → ℂ)
    (he : coefficientNorm ((∏ i,(X-C (values i)))-p) ≤ (1/2:ℝ)^bits) :
    ∀ i, ‖values i‖ ≤ 5/4 := by
  obtain ⟨roots,hfactor⟩ := exists_monic_root_factorization p hp hd
  have hr (i : Fin n) : ‖roots i‖ ≤ 1 := by
    apply hu
    change p.eval (roots i)=0
    rw [hfactor,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let q : ℂ[X] := ∏ i,(X-C (values i))
  have hqd : q.natDegree=n := NLARootDerivativeCandidates.rootProduct_natDegree n values
  have hdeg : (q-p).natDegree ≤ n :=
    (natDegree_sub_le q p).trans (by simp only [hqd,hd,max_self]; exact le_rfl)
  have hsmall := requested_error_small n bits hn hbits
  have hpower := quarter_cover_power n bits (by omega : 3*n ≤ bits)
  intro i
  have hroot : (homotopyPolynomial p q 1).eval (values i)=0 := by
    have hq : q.eval (values i)=0 := by
      dsimp [q]
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simpa [homotopyPolynomial] using hq
  obtain ⟨j,hj⟩ := homotopy_root_cover hn p q roots hfactor hr hdeg
    ((1/2:ℝ)^bits) (1/4) (by norm_num) he hsmall hpower
    1 (by norm_num) (by norm_num) (values i) hroot
  have hb := norm_le_norm_sub_add (values i) (roots j)
  linarith [hr j]

theorem normalized_charpoly_unit (n : ℕ) (H : CMatrix n) (hH : ‖H‖ ≤ 2) :
    ∀ z : ℂ,(normalizedCircle n 0 2 H.charpoly).IsRoot z → ‖z‖ ≤ 1 := by
  apply NLARootChildNormalization.normalized_two_unit
  intro z hz
  exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm H z hz).trans hH

theorem normalized_charpoly_monic_degree (n : ℕ) (H : CMatrix n) :
    (normalizedCircle n 0 2 H.charpoly).Monic ∧
      (normalizedCircle n 0 2 H.charpoly).natDegree=n := by
  apply normalizedCircle_monic_degree n 0 2 (by norm_num) H.charpoly (Matrix.charpoly_monic H)
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]

theorem seed_scaled_nodes_norm (n L : ℕ) (hn : 0 < n) (H : CMatrix n) (hH : ‖H‖ ≤ 2)
    (values : Fin n → ℂ)
    (he : coefficientNorm ((∏ i,(X-C (values i)))-normalizedCircle n 0 2 H.charpoly) ≤
      (1/2:ℝ)^seedBits n L) : ∀ i, ‖2*values i‖ ≤ 5/2 := by
  obtain ⟨hp,hd⟩ := normalized_charpoly_monic_degree n H
  have hv := coefficient_error_nodes_norm n (seedBits n L) hn (seedBits_ge n L hn)
    (normalizedCircle n 0 2 H.charpoly) hp hd (normalized_charpoly_unit n H hH) values he
  intro i
  rw [norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith [hv i]

theorem seed_scaled_coefficient_error (n L : ℕ) (p : ℂ[X]) (values : Fin n → ℂ)
    (he : coefficientNorm ((∏ i,(X-C (values i)))-normalizedCircle n 0 2 p) ≤
      (1/2:ℝ)^seedBits n L) :
    coefficientNorm (p-(∏ i,(X-C (2*values i)))) ≤ (2:ℝ)^n*(1/2:ℝ)^seedBits n L := by
  rw [NLARootFactorErrorMerge.coefficientNorm_eq] at he ⊢
  exact NLARootFactorErrorMerge.rescaled_child_error p values (seedBits n L) he

end NLARootSeedActualRootBounds
end
