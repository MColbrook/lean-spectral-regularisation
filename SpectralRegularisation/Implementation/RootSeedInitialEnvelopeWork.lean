module

public import SpectralRegularisation.Implementation.RootSeedOriginalCertificateWork

@[expose] public section

/-! Initial H envelope for the computed seed. The original dyadic exponent
also bounds the individual basis norms, dimension, and inverse node gaps,
as required before constructing the later executed structured source data. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitialEnvelope
open Matrix DeterministicSpectralRegularisation
  NLARootSeedTriangularSubstitutionAlgebra NLARootSeedTriangularSubstitutionBounds
  NLARootSeedTriangularSubstitutionDyadic NLARootSeedOriginalBasis NLARootSeedOriginalCertificate
open scoped BigOperators Matrix.Norms.L2Operator

theorem exponent_lower (n L : ℕ) (hn : 2 ≤ n) (hL : 1 ≤ L) :
    7 ≤ (256*n*L)^8 ∧ 4*L ≤ (256*n*L)^8 := by
  have hb : 64*n*n*L ≤ (256*n*L)^8 := by
    simpa only [Nat.sub_add_cancel hL] using NLARootSeedPolePrecision.bits_dominate_jitter n (L-1) hn
  have hn2 : 4 ≤ n*n := by nlinarith only [hn]
  have hm := Nat.mul_le_mul_right L hn2
  constructor <;> nlinarith only [hb,hm,hL]

theorem dyadic_envelope (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (100:ℝ) ≤ (2:ℝ)^((256*n*L)^8) ∧ (n:ℝ)^4 ≤ (2:ℝ)^((256*n*L)^8) ∧
      (2:ℝ)^L ≤ (2:ℝ)^((256*n*L)^8) ∧ 8*(n:ℝ)/delta ≤ (2:ℝ)^((256*n*L)^8) := by
  have hL := cover_level_positive n L delta hn hd hu hCover
  have he := exponent_lower n L hn hL
  have hSmall : (100:ℝ) ≤ (2:ℝ)^7 := by norm_num
  have hLevel : L ≤ (256*n*L)^8 := (by omega : L ≤ 4*L).trans he.2
  have hDim := cover_dimension n L delta hd hu hCover
  have hPow : (n:ℝ)^4 ≤ ((2:ℝ)^L)^4 := by gcongr
  have hLarge : ((2:ℝ)^L)^4 ≤ (2:ℝ)^((256*n*L)^8) := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hLevelPower : (2:ℝ)^L ≤ (2:ℝ)^((256*n*L)^8) := pow_le_pow_right₀ (by norm_num) hLevel
  refine ⟨hSmall.trans (pow_le_pow_right₀ (by norm_num) he.1),hPow.trans hLarge,hLevelPower,?_⟩
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hRatio : 8*(n:ℝ)/delta ≤ 64*(n:ℝ)/delta :=
    div_le_div_of_nonneg_right (by nlinarith only [hn0]) hd.le
  exact hRatio.trans (hCover.trans hLevelPower)

theorem inverse_gap (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (values : Fin n → ℂ)
    (hPairwise : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖) :
    ∀ i j : Fin n,i≠j → ‖values i-values j‖⁻¹ ≤ (2:ℝ)^((256*n*L)^8) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hStep : 0 < delta/(8*(n:ℝ)) := by positivity
  intro i j hij
  calc
    _ ≤ (delta/(8*(n:ℝ)))⁻¹ := inv_anti₀ hStep (hPairwise i j hij)
    _=8*(n:ℝ)/delta := by field_simp [ne_of_gt hd,ne_of_gt hnR]
    _ ≤ _ := (dyadic_envelope n L delta hn hd hu hCover).2.2.2

theorem individual_composed_bounds {n : ℕ} (R L U W S V : CMatrix n) (scale : ℝ)
    (hs : 1 ≤ scale) (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1)
    (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127) (hS : ‖S‖ ≤ scale) (hV : ‖V‖ ≤ scale^(4*n)) :
    ‖R*U*S‖ ≤ (51/50:ℝ)*scale^(4*n+1) ∧ ‖V*W*L‖ ≤ (51/50:ℝ)*scale^(4*n+1) := by
  have hRU : ‖R*U‖ ≤ 51/50 := (norm_mul_le _ _).trans (by
    have h := mul_le_mul hR hU (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 100/99)
    norm_num at h ⊢
    linarith only [h])
  have hWL : ‖W*L‖ ≤ 51/50 := (norm_mul_le _ _).trans (by
    have h := mul_le_mul hW hL (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 128/127)
    norm_num at h ⊢
    linarith only [h])
  have hs0 : 0 ≤ scale := zero_le_one.trans hs
  have hPower : scale ≤ scale^(4*n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hs (show 1 ≤ 4*n+1 by omega)
  have hVPower : scale^(4*n) ≤ scale^(4*n+1) := pow_le_pow_right₀ hs (by omega)
  constructor
  · exact (norm_mul_le _ _).trans ((mul_le_mul hRU (hS.trans hPower) (norm_nonneg _) (by norm_num)).trans le_rfl)
  · rw [mul_assoc]
    calc
      _ ≤ ‖V‖*‖W*L‖ := norm_mul_le _ _
      _ ≤ scale^(4*n+1)*(51/50:ℝ) :=
        mul_le_mul (hV.trans hVPower) hWL (norm_nonneg _) (pow_nonneg hs0 _)
      _=(51/50:ℝ)*scale^(4*n+1) := by ring

end NLARootSeedInitialEnvelope
end
