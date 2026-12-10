module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhasePaddedBudget

theorem degree_budget_bounds (K n A : ℕ) (hA : 1 ≤ A) (hK : K ≤ 4*n+3) :
    2*n+64*A ≤ K+2*n+128*A ∧ K+2*n+128*A ≤ 3*(2*n+64*A) := by omega

theorem node_bound_transfer (K n A : ℕ) (hn : 0<n) (hA : 1 ≤ A) (hK : K ≤ 4*n+3)
    (a v : ℝ) (ha : 0 ≤ a)
    (hRetain : a/(10*(1000*(n:ℝ)*((K:ℝ)+2*n+128*A))) ≤ v) :
    a/(65536*(n:ℝ)*(2*n+64*A)) ≤ v := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hJ : (K:ℝ)+2*n+128*A ≤ 3*(2*(n:ℝ)+64*A) := by
    exact_mod_cast (degree_budget_bounds K n A hA hK).2
  have hD1 : 0<65536*(n:ℝ)*(2*n+64*A) := by positivity
  have hD2 : 0<10*(1000*(n:ℝ)*((K:ℝ)+2*n+128*A)) := by positivity
  apply le_trans _ hRetain
  apply (div_le_div_iff₀ hD1 hD2).2
  apply mul_le_mul_of_nonneg_left _ ha
  have h:=mul_le_mul_of_nonneg_left hJ (show (0:ℝ) ≤ 10000*n by positivity)
  nlinarith [show (0:ℝ) ≤ n*(2*(n:ℝ)+64*A) by positivity]

theorem radius_bound_transfer (K n A : ℕ) (hn : 0<n) (hA : 1 ≤ A)
    (radius : ℝ) (hBound : radius ≤ 1+1/(500*((K:ℝ)+2*n+128*A))) :
    radius ≤ 1+1/(500*(2*(n:ℝ)+64*A)) := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hJ : 2*(n:ℝ)+64*A ≤ (K:ℝ)+2*n+128*A := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) A]
  have hD1 : 0<500*((K:ℝ)+2*n+128*A) := by positivity
  have hD2 : 0<500*(2*(n:ℝ)+64*A) := by positivity
  have hdiv : (1:ℝ)/(500*((K:ℝ)+2*n+128*A)) ≤ 1/(500*(2*(n:ℝ)+64*A)) := by
    apply (div_le_div_iff₀ hD1 hD2).2
    nlinarith
  linarith

end NLAPhasePaddedBudget
