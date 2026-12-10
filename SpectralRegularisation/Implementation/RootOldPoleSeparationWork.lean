module

public import SpectralRegularisation.Implementation.RootOldPoleSeedDiscriminantWork

@[expose] public section

/-! Quantitative separation from the original poles, using actual root
factorizations and the accepted rank-one characteristic identity. There
is no oracle for pole separation or for a future computed spectrum. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleSeparation
open DeterministicSpectralRegularisation Matrix Polynomial
  NLARootOldPoleDirections NLARootOldPoleSeedDiscriminant
open scoped BigOperators Matrix.Norms.L2Operator

theorem eval_product_upper {n : ℕ} (p : Polynomial ℂ) (values : Fin n → ℂ)
    (hFactor : p=∏ i,(X-C (values i))) (z : ℂ) (hz : ‖z‖ ≤ 2)
    (hValues : ∀ i,‖values i‖ ≤ 2) (j : Fin n) :
    ‖p.eval z‖ ≤ ‖z-values j‖*(4:ℝ)^(n-1) := by
  classical
  have hOther : (∏ i∈Finset.univ.erase j,‖z-values i‖) ≤ (4:ℝ)^(n-1) := by
    calc
      _ ≤ ∏ _i∈(Finset.univ : Finset (Fin n)).erase j,(4:ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _;exact norm_nonneg _
        · intro i _;exact (norm_sub_le z (values i)).trans (by linarith only [hz,hValues i])
      _=_ := by simp
  rw [hFactor,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod]
  rw [←Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun i=>‖z-values i‖) (Finset.mem_univ j)]
  exact mul_le_mul_of_nonneg_left hOther (norm_nonneg _)

theorem old_pole_eval_norm {n : ℕ} (B X Y : CMatrix n) (values : Fin n → ℂ)
    (hXY : X*Y=1) (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (a b sigma : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ sigma) (i : Fin n) :
    ‖(B+(sigma:ℂ) • outerProduct (rightDirection X a) (leftDirection Y b)).charpoly.eval (values i)‖=
      sigma*a*b*‖B.charpoly.derivative.eval (values i)‖ := by
  rw [old_pole_eval B X Y values hXY hYX hB]
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hs]
  ring

theorem quantitative_old_pole_separation {n : ℕ} (B X Y : CMatrix n) (values roots : Fin n → ℂ)
    (hXY : X*Y=1) (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (a b sigma gap : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ sigma) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖)
    (hOld : ∀ i,‖values i‖ ≤ 2) (hRoots : ∀ j,‖roots j‖ ≤ 2)
    (hFactor : (B+(sigma:ℂ) • outerProduct (rightDirection X a) (leftDirection Y b)).charpoly=
      ∏ j,(Polynomial.X-Polynomial.C (roots j))) (i j : Fin n) :
    sigma*a*b*gap^(n-1) ≤ ‖roots j-values i‖*(4:ℝ)^(n-1) := by
  have hLower:=mul_le_mul_of_nonneg_left
    (derivative_lower B X Y values hYX hB gap hg hDifference i)
    (mul_nonneg (mul_nonneg hs ha) hb)
  have hUpper:=eval_product_upper _ roots hFactor (values i) (hOld i) hRoots j
  rw [old_pole_eval_norm B X Y values hXY hYX hB a b sigma ha hb hs i] at hUpper
  simpa only [norm_sub_rev] using hLower.trans hUpper

theorem old_pole_distance_lower {n : ℕ} (B X Y : CMatrix n) (values roots : Fin n → ℂ)
    (hXY : X*Y=1) (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (a b sigma gap : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ sigma) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖)
    (hOld : ∀ i,‖values i‖ ≤ 2) (hRoots : ∀ j,‖roots j‖ ≤ 2)
    (hFactor : (B+(sigma:ℂ) • outerProduct (rightDirection X a) (leftDirection Y b)).charpoly=
      ∏ j,(Polynomial.X-Polynomial.C (roots j))) (i j : Fin n) :
    sigma*a*b*gap^(n-1)/(4:ℝ)^(n-1) ≤ ‖roots j-values i‖ := by
  exact (div_le_iff₀ (by positivity : (0:ℝ)<(4:ℝ)^(n-1))).mpr
    (quantitative_old_pole_separation B X Y values roots hXY hYX hB a b sigma gap
      ha hb hs hg hDifference hOld hRoots hFactor i j)

end NLARootOldPoleSeparation
end
