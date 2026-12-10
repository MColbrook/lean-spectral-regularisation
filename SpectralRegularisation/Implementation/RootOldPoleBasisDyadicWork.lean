module

public import SpectralRegularisation.Implementation.RootOldPoleScaleLowerWork
public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionDyadicWork

@[expose] public section

/-! The stronger executed normalization estimates yield small dyadic
direction-scale exponents. The original manuscript H is not squared.
The attributed triangular scale-cover argument is reused exactly. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleBasisDyadic
open DeterministicSpectralRegularisation Matrix NLARootOldPoleFrobenius
  NLARootSeedTriangularSubstitutionBounds NLARootSeedTriangularSubstitutionDyadic
  NLARootOldPoleScaleLower
open scoped Matrix.Norms.L2Operator

theorem raw_condition_dyadic (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1) ≤ (2:ℝ)^(64*n*n*L) := by
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs:=scale_cover n L delta hn hd hu hCover
  have hs0 : 0 ≤ scale n 4 (delta/(8*(n:ℝ))) :=
    zero_le_one.trans (scale_ge_one n 4 (delta/(8*(n:ℝ))) (by norm_num) (by positivity))
  have hp:=pow_le_pow_left₀ hs0 hs (4*n+1)
  calc
    _ ≤ 2*((2:ℝ)^(4*n*(L+1)))^(4*n+1) :=
      mul_le_mul (by norm_num : (51/50:ℝ) ≤ 2) hp (pow_nonneg hs0 _) (by norm_num)
    _=(2:ℝ)^((4*n*(L+1))*(4*n+1)+1) := by rw [←pow_mul,pow_succ];ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num)
      (exponent_margin n L hn (cover_level_positive n L delta hn hd hu hCover))

theorem normalized_basis_dyadic {n L : ℕ} (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (Xold Yold X Y : CMatrix n)
    (hRaw : ‖Xold‖*‖Yold‖ ≤ (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1))
    (hRight : ‖X‖ ≤ (n:ℝ)) (hLeft : ‖Y‖ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖)) :
    ‖X‖ ≤ (2:ℝ)^(64*n*n*L+L+1) ∧ ‖Y‖ ≤ (2:ℝ)^(64*n*n*L+L+1) := by
  have hN:=cover_dimension n L delta hd hu hCover
  have hP:=hRaw.trans (raw_condition_dyadic n L delta hn hd hu hCover)
  constructor
  · exact hRight.trans (hN.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  · calc
      _ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖) := hLeft
      _ ≤ 2*(2:ℝ)^L*(2:ℝ)^(64*n*n*L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) hP
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _=(2:ℝ)^(64*n*n*L+L+1) := by simp only [pow_add,pow_one];ring

theorem normalized_scales_dyadic {n L : ℕ} (delta : ℝ) (hn : 2 ≤ n)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (Xold Yold X Y : CMatrix n)
    (hRaw : ‖Xold‖*‖Yold‖ ≤ (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1))
    (hRight : ‖X‖ ≤ (n:ℝ)) (hLeft : ‖Y‖ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖)) :
    ((2:ℝ)^(3*L+2*(64*n*n*L+L+1)+1))⁻¹ ≤ fieldScale X ∧
      ((2:ℝ)^(3*L+2*(64*n*n*L+L+1)+1))⁻¹ ≤ fieldScale Y := by
  have hN:=cover_dimension n L delta hd hu hCover
  obtain ⟨hx,hy⟩:=normalized_basis_dyadic delta hn hd hu hCover Xold Yold X Y hRaw hRight hLeft
  exact ⟨field_scale_dyadic (by omega) hN X hx,field_scale_dyadic (by omega) hN Y hy⟩

end NLARootOldPoleBasisDyadic
end
