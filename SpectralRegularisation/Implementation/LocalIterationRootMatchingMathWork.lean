module

public import SpectralRegularisation.Implementation.RootSeedActualRootBoundsWork

@[expose] public section

/-! Radius-two consequence of the attributed coefficient homotopy matching
theorem exported by the pinned accepted Solution (the separate matching
module must not be reimported beside that Solution). This is a mathematical
matching of actual computed words, not a
runtime root-list or a machine permutation oracle. Repeated roots are allowed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRootMatchingMath
open Polynomial NLARootResidualCover NLARootCircleNormalizationMath
  NLARootQuerySplit NLAPolynomialCoefficientL1
open scoped BigOperators

theorem normalized_sub (n : ℕ) (p q : ℂ[X]) :
    normalizedCircle n 0 2 (p-q)=normalizedCircle n 0 2 p-normalizedCircle n 0 2 q := by
  apply Polynomial.funext
  intro z
  simp only [normalizedCircle_eval,Polynomial.eval_sub]
  ring

theorem normalized_coefficientNorm_le (n : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ n) :
    coefficientNorm (normalizedCircle n 0 2 p) ≤ coefficientNorm p := by
  rw [NLARootFactorErrorMerge.coefficientNorm_eq,NLARootFactorErrorMerge.coefficientNorm_eq]
  apply coeffNorm_le_of_coeff_le
  intro j
  rw [normalizedCircle_coeff,Polynomial.taylor_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hj : j ≤ n
  · have hScale : (2:ℝ)⁻¹^n*2^j ≤ 1 := by
      calc
        _ ≤ (2:ℝ)⁻¹^n*2^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
        _ = 1 := by rw [←mul_pow];norm_num
    exact mul_le_of_le_one_right (norm_nonneg _) hScale
  · have hz : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (Nat.lt_of_not_ge hj))
    rw [hz,norm_zero,zero_mul]

theorem coefficient_error_matching_radius_two {n : ℕ} (hn : 0 < n) (p q : ℂ[X])
    (hp : p.Monic) (hq : q.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a b : Fin n → ℂ) (hA : p=∏ i,(X-C (a i))) (hB : q=∏ i,(X-C (b i)))
    (hNorm : ∀ i,‖a i‖ ≤ 2) (e : ℝ)
    (hError : coefficientNorm (p-q) ≤ e) (hSmall : e < ((2:ℝ)^n)⁻¹) :
    ∃ σ : Equiv.Perm (Fin n),∀ i,‖a i-b (σ i)‖ ≤ 8*(n:ℝ)*e^((n:ℝ)⁻¹) := by
  let pn:=normalizedCircle n 0 2 p
  let qn:=normalizedCircle n 0 2 q
  let an:=normalizedRoots a 0 2
  let bn:=normalizedRoots b 0 2
  obtain ⟨hpm,hpd⟩:=normalizedCircle_monic_degree n 0 2 (by norm_num) p hp hdp
  obtain ⟨hqm,hqd⟩:=normalizedCircle_monic_degree n 0 2 (by norm_num) q hq hdq
  have hAN : pn=∏ i,(X-C (an i)) := by
    dsimp [pn,an]
    rw [hA,normalizedCircle_rootProduct a 0 2 (by norm_num)]
  have hBN : qn=∏ i,(X-C (bn i)) := by
    dsimp [qn,bn]
    rw [hB,normalizedCircle_rootProduct b 0 2 (by norm_num)]
  have hUnit (i : Fin n) : ‖an i‖ ≤ 1 := by
    rw [show ‖an i‖=‖a i‖/2 by
      dsimp [an]
      rw [normalizedRoots_norm a 0 2 (by norm_num),sub_zero]]
    linarith [hNorm i]
  have hErr : coefficientNorm (qn-pn) ≤ e := by
    have hd : (p-q).natDegree ≤ n :=
      (natDegree_sub_le p q).trans (by simp only [hdp,hdq,max_self];exact le_rfl)
    have hOpp : coefficientNorm (qn-pn)=coefficientNorm (pn-qn) := by
      rw [NLARootFactorErrorMerge.coefficientNorm_eq,NLARootFactorErrorMerge.coefficientNorm_eq]
      exact NLARootFactorErrorMerge.coeffNorm_sub_comm _ _
    rw [hOpp]
    change coefficientNorm (normalizedCircle n 0 2 p-normalizedCircle n 0 2 q) ≤ e
    rw [←normalized_sub]
    exact (normalized_coefficientNorm_le n (p-q) hd).trans hError
  obtain ⟨σ,hσ⟩:=NLACoefficientRootMatching.coefficient_error_matching hn pn qn hpm hqm hpd hqd
    an bn hAN hBN hUnit e hErr hSmall
  refine ⟨σ,fun i=>?_⟩
  have hDiff : a i-b (σ i)=(2:ℂ)*(an i-bn (σ i)) := by
    dsimp [an,bn,normalizedRoots]
    norm_num
    ring
  rw [hDiff,norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith [hσ i]

theorem actual_dyadic_error_small (n bits : ℕ) (hn : 0 < n) (hb : 3*n+1 ≤ bits) :
    (2:ℝ)^n*(1/2:ℝ)^bits < ((2:ℝ)^n)⁻¹ := by
  calc
    _ ≤ (1/4:ℝ)^n := NLARootSeedActualRootBounds.quarter_cover_power n bits (by omega)
    _ < (1/2:ℝ)^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    _ = ((2:ℝ)^n)⁻¹ := by rw [one_div,inv_pow]

end NLALocalIterationRootMatchingMath
end

