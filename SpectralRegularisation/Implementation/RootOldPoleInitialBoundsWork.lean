module

public import SpectralRegularisation.Implementation.RootOldPoleDiscriminantWork

@[expose] public section

/-! Quantitative consumers for the actual first old-pole update. The matrix
norm cap comes from the strict seed error and the perturbation budget.
The original coarse B<=2 estimate is not enlarged by a positive amount. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialBounds
open DeterministicSpectralRegularisation Matrix WithLp
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant
open scoped Matrix.Norms.L2Operator

theorem field_scale_n_le_one {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n) :
    fieldScale A*(n:ℝ) ≤ 1 := by
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hF:=frobeniusSquared_nonneg A
  have hD : 0 < (n:ℝ)*(1+frobeniusSquared A) := by positivity
  have hNF : 0 ≤ (n:ℝ)*frobeniusSquared A := mul_nonneg hN.le hF
  unfold fieldScale
  rw [←one_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hD).mpr
  nlinarith only [hNF]

theorem field_scale_le_one {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n) : fieldScale A ≤ 1 := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h:=mul_le_mul_of_nonneg_left hN (field_scale_positive hn A).le
  simp only [mul_one] at h
  exact h.trans (field_scale_n_le_one hn A)

theorem starter_scale_le_h (n : ℕ) (hn : 1 ≤ n) (h G0 : ℝ) (hh : 0 ≤ h) :
    starterScale n h G0 ≤ h := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hPower : (1:ℝ) ≤ (n:ℝ)^10 := one_le_pow₀ hN
  have hDiv : h/(n:ℝ)^10 ≤ h :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hPower)).mpr (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPower hh)
  exact (starter_scale_le_radius n h G0).trans hDiv

theorem eta_le_delta_div (n L : ℕ) (delta : ℝ) (hn : 1 ≤ n) (hL : 1 ≤ L) (hd : 0 ≤ delta) :
    delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)) ≤ delta/(2:ℝ)^30 := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hLevel : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have hN2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hN
  have hNL : (1:ℝ) ≤ (n:ℝ)^2*(L:ℝ) := by
    simpa only [one_mul] using
      mul_le_mul hN2 hLevel (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (n:ℝ))
  have hBase : 0 < (2:ℝ)^30 := by positivity
  have hD : (2:ℝ)^30 ≤ (2:ℝ)^30*(n:ℝ)^2*(L:ℝ) := by
    have h:=mul_le_mul_of_nonneg_left hNL hBase.le
    simpa only [mul_one,mul_assoc] using h
  exact div_le_div_of_nonneg_left hd hBase hD

theorem level_positive (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) : 1 ≤ L := by
  by_contra h
  have hZero : L=0 := by omega
  rw [hZero,pow_zero] at hCover
  have hN : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h:= (div_le_iff₀ hd).mp hCover
  nlinarith only [h,hN,hu]

theorem scaled_outer_norm {n : ℕ} (sigma : ℝ) (hs : 0 ≤ sigma) (u v : Fin n → ℂ)
    (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1) :
    ‖(sigma:ℂ) • outerProduct u v‖ ≤ sigma := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  have h:=mul_le_mul_of_nonneg_left (outer_norm_le_one u v hu hv) hs
  simpa only [mul_one] using h

theorem seed_update_error {n : ℕ} (A B U : CMatrix n) (delta sigma : ℝ) (hd : 0 < delta)
    (hSeed : ‖B-A‖ < delta/4) (hUpdate : ‖U‖ ≤ sigma) (hBudget : sigma ≤ delta/1024) :
    ‖B+U-A‖ < delta/3 := by
  have he : B+U-A=(B-A)+U := by abel
  rw [he]
  have h:=norm_add_le (B-A) U
  nlinarith only [h,hSeed,hUpdate,hBudget,hd]

theorem seed_update_norm {n : ℕ} (A B U : CMatrix n) (delta sigma : ℝ)
    (hd : 0 < delta) (hu : delta < 1/2) (hA : ‖A‖ ≤ 1)
    (hSeed : ‖B-A‖ < delta/4) (hUpdate : ‖U‖ ≤ sigma) (hBudget : sigma ≤ delta/1024) :
    ‖B+U‖ ≤ 2 := by
  have hError:=seed_update_error A B U delta sigma hd hSeed hUpdate hBudget
  have he : B+U=(B+U-A)+A := by abel
  have h:=norm_add_le (B+U-A) A
  rw [←he] at h
  nlinarith only [h,hError,hA,hu]

theorem retention_preserves_G0 (n : ℕ) (hn : 2 ≤ n) (G0 D E : ℝ) (hG : 0 < G0)
    (hD : 16*G0 ≤ D) (hRetention : (1-1/(500*(n:ℝ)^3))*D ≤ E) : 8*G0 ≤ E := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hPower : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hN
  have hDiv : (1:ℝ)/(500*(n:ℝ)^3) ≤ 1/2 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 500*(n:ℝ)^3)).mpr (by nlinarith only [hPower])
  have hFactor : (1/2:ℝ) ≤ 1-1/(500*(n:ℝ)^3) := by linarith only [hDiv]
  have hD0 : 0 ≤ D := by nlinarith only [hG,hD]
  have h:=mul_le_mul_of_nonneg_right hFactor hD0
  nlinarith only [h,hD,hRetention]

theorem separable_of_discr_lower {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n) (G0 : ℝ)
    (hG : 0 < G0) (hLower : G0 ≤ ‖B.charpoly.discr‖) : B.charpoly.Separable := by
  by_contra hNot
  have hZero: B.charpoly.discr=0 :=
    (monic_discriminant_zero_iff_not_separable B.charpoly B.charpoly_monic
      (by simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin];omega)).mpr hNot
  rw [hZero,norm_zero] at hLower
  linarith only [hG,hLower]

end NLARootOldPoleInitialBounds
end
