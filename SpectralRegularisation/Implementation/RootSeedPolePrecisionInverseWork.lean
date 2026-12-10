module

public import SpectralRegularisation.Implementation.RootSeedPolePrecisionNatWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientInverseWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPolePrecision
open DeterministicSpectralRegularisation NLARootSeedCoefficientMatrix NLARootSeedCoefficientInverse
open scoped Matrix.Norms.L2Operator

theorem coefficientScale_le_two_pow (n : ℕ) : coefficientScale n ≤ (2:ℝ)^(4*n) := by
  have hN : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast successor_le_two_pow n
  have h6 : (6:ℝ)^n ≤ ((2:ℝ)^3)^n := by gcongr <;> norm_num
  unfold coefficientScale
  calc
    _ ≤ (2:ℝ)^n*((2:ℝ)^3)^n := mul_le_mul hN h6 (by positivity) (by positivity)
    _=(2:ℝ)^(4*n) := by
      rw [←pow_mul,←pow_add]
      congr 1
      omega

theorem clipped_inverse_le_two_pow {n : ℕ} (H : CMatrix n)
    (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ (100:ℝ)/99)
    (eta : ℝ) (heta : 0 < eta) (hSmall : eta ≤ (1:ℝ)/128)
    (L : ℕ) (hLower : (1/2:ℝ)^L ≤ eta) :
    ‖(candidateCoefficientMatrix (NLARootSeedClipping.clippedH H eta))⁻¹‖ ≤
      (2:ℝ)^(17*n*n*(L+1)) := by
  have hOld := clipped_candidate_inverse_norm_le H hH hNorm eta heta hSmall
  have hScale := coefficientScale_le_two_pow n
  have hScaleNonneg : 0 ≤ coefficientScale n := by unfold coefficientScale; positivity
  have hScalePow : coefficientScale n^(4*n) ≤ ((2:ℝ)^(4*n))^(4*n) := by
    gcongr
  have hInv : eta⁻¹ ≤ (2:ℝ)^L := by
    rw [←one_div]
    apply (div_le_iff₀ heta).mpr
    have hCancel : (2:ℝ)^L*(1/2:ℝ)^L=1 := by rw [←mul_pow]; norm_num
    calc
      (1:ℝ)=(2:ℝ)^L*(1/2:ℝ)^L := hCancel.symm
      _ ≤ (2:ℝ)^L*eta := mul_le_mul_of_nonneg_left hLower (by positivity)
  have hInvPow : (eta⁻¹)^(n*(n-1)/2) ≤ ((2:ℝ)^L)^(n*(n-1)/2) := by
    gcongr
  calc
    _ ≤ coefficientScale n^(4*n)/eta^(n*(n-1)/2) := hOld
    _=coefficientScale n^(4*n)*(eta⁻¹)^(n*(n-1)/2) := by simp only [div_eq_mul_inv,inv_pow]
    _ ≤ ((2:ℝ)^(4*n))^(4*n)*((2:ℝ)^L)^(n*(n-1)/2) :=
      mul_le_mul hScalePow hInvPow (by positivity) (by positivity)
    _=(2:ℝ)^(16*n*n+L*(n*(n-1)/2)) := by
      rw [←pow_mul,←pow_mul,←pow_add]
      congr 1
      ring
    _ ≤ _ := by exact_mod_cast
      (Nat.pow_le_pow_right (by decide : 0 < 2) (inverse_exponent_bound n L))

end NLARootSeedPolePrecision
end
