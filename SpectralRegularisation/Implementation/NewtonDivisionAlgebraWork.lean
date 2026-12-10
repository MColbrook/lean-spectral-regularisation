module

public import Mathlib.Data.Nat.Log
public import SpectralRegularisation.Implementation.NewtonReciprocalWork

@[expose] public section

/-! A computed least-dyadic reciprocal and fixed-degree reversal division.
Every inverse approximation is the explicit checked Newton recurrence.
No multiplication-program or running-time assertion is made here. -/

noncomputable section

namespace NLANewtonDivisionAlgebra

open Polynomial NLANewtonReciprocal

variable {K : Type*} [Field K]

def dyadicOrder (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

theorem le_dyadicOrder (n : ℕ) : n ≤ dyadicOrder n := Nat.le_pow_clog (by decide) n

theorem dyadicOrder_positive (n : ℕ) : 0 < dyadicOrder n := pow_pos (by decide) _

theorem dyadicOrder_lt_twice (n : ℕ) : dyadicOrder n < 2 * max 1 n := by
  by_cases hn : n ≤ 1
  · have hc : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one hn 2
    simp only [dyadicOrder, hc, pow_zero]
    omega
  · have hn' : 1 < n := by omega
    have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
    have hPos := Nat.clog_pos (by decide : 1 < 2) hn'
    have hK : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos hPos).symm
    rw [dyadicOrder, hK, pow_succ, Nat.max_eq_right (by omega : 1 ≤ n)]
    omega

def inverseAt (f : K[X]) (n : ℕ) : K[X] :=
  truncate n (inverseApprox f (Nat.clog 2 n))

theorem inverseAt_zero (f : K[X]) : inverseAt f 0 = 0 := truncate_zero_count _

theorem inverseAt_degree (f : K[X]) (n : ℕ) : (inverseAt f n).degree < (n : WithBot ℕ) :=
  truncate_degree n _

theorem inverseAt_precision (f : K[X]) (n : ℕ) (hf : f.coeff 0 ≠ 0) :
    ReciprocalPrecision n f (inverseAt f n) :=
  precision_truncate n f _ (precision_weaken n (dyadicOrder n) f _ (le_dyadicOrder n)
    (inverseApprox_precision f hf (Nat.clog 2 n)))

theorem inverseAt_precision_zero_or_nonzero (f : K[X]) (n : ℕ)
    (hf : n = 0 ∨ f.coeff 0 ≠ 0) : ReciprocalPrecision n f (inverseAt f n) := by
  rcases hf with rfl | hf
  · simp [ReciprocalPrecision]
  · exact inverseAt_precision f n hf

theorem inverseAt_product (f : K[X]) (n : ℕ) (hn : 0 < n) (hf : f.coeff 0 ≠ 0) :
    truncate n (f * inverseAt f n) = 1 :=
  precision_mod_product n f _ hn (inverseAt_precision f n hf)

theorem monic_reverse_inverseAt_precision (g : K[X]) (hg : g.Monic) (n : ℕ) :
    ReciprocalPrecision n g.reverse (inverseAt g.reverse n) := by
  apply inverseAt_precision
  rw [monic_reverse_constant g hg]
  exact one_ne_zero

theorem truncate_product_left (n : ℕ) (p q : K[X]) :
    truncate n (p * q) = truncate n (truncate n p * q) := by
  apply modByMonic_eq_of_dvd_sub (monic_X_pow n)
  convert dvd_mul_of_dvd_left (truncate_difference n p) q using 1 <;> ring

theorem newtonStep_truncate_input (n : ℕ) (f g : K[X]) :
    newtonStep f n g = newtonStep (truncate (2 * n) f) n g := by
  apply modByMonic_eq_of_dvd_sub (monic_X_pow (2 * n))
  have hNegative : X ^ (2 * n) ∣ truncate (2 * n) f - f := by
    simpa only [neg_sub] using (dvd_neg.mpr (truncate_difference (2 * n) f) :
      X ^ (2 * n) ∣ -(f - truncate (2 * n) f))
  convert dvd_mul_of_dvd_left hNegative (g * g) using 1 <;> ring

/-- Only two finite products are needed: first truncate f*g, then multiply
g by the finite correction table and retain its first 2*n coefficients. -/
theorem newtonStep_truncate_first_product (n : ℕ) (f g : K[X]) :
    newtonStep f n g = truncate (2 * n) (g * (2 - truncate (2 * n) (f * g))) := by
  apply modByMonic_eq_of_dvd_sub (monic_X_pow (2 * n))
  have hNegative : X ^ (2 * n) ∣ truncate (2 * n) (f * g) - f * g := by
    simpa only [neg_sub] using (dvd_neg.mpr (truncate_difference (2 * n) (f * g)) :
      X ^ (2 * n) ∣ -(f * g - truncate (2 * n) (f * g)))
  convert dvd_mul_of_dvd_right hNegative g using 1 <;> ring

theorem correction_support (n : ℕ) (hn : 0 < n) (p : K[X]) :
    (2 - truncate (2 * n) p).degree < ((2 * n : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub, truncate_coeff_above (2 * n) p i hi]
  have hi0 : i ≠ 0 := by omega
  rw [show (2 : K[X]) = 1 + 1 by ring, coeff_add]
  simp [coeff_one, hi0]

theorem natDegree_lt_of_support (n : ℕ) (p : K[X]) (hn : 0 < n)
    (hp : p.degree < (n : WithBot ℕ)) : p.natDegree < n := by
  by_cases hp0 : p = 0
  · simpa only [hp0, natDegree_zero] using hn
  · rw [degree_eq_natDegree hp0] at hp
    exact_mod_cast hp

theorem reflect_support (n : ℕ) (p : K[X]) (hn : 0 < n)
    (hp : p.degree < (n : WithBot ℕ)) : (reflect (n - 1) p).degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_reflect, revAt_eq_self_of_lt (by omega : n - 1 < i)]
  exact (degree_lt_iff_coeff_zero p n).mp hp i hi

theorem reflected_low_degree_dvd (N d : ℕ) (r : K[X]) (hdN : d < N)
    (hr : r.degree < (d : WithBot ℕ)) : X ^ (N - d) ∣ reflect (N - 1) r := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_reflect, revAt_le (by omega : i ≤ N - 1)]
  exact (degree_lt_iff_coeff_zero r d).mp hr (N - 1 - i) (by omega)

theorem quotient_support (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hN : g.natDegree < N) (hp : p.degree < (N : WithBot ℕ)) :
    (p /ₘ g).degree < ((N - g.natDegree : ℕ) : WithBot ℕ) := by
  by_cases hQ : p /ₘ g = 0
  · simp [hQ]
  · rw [degree_eq_natDegree hQ, natDegree_divByMonic p hg]
    have hP := natDegree_lt_of_support N p (by omega) hp
    exact_mod_cast (show p.natDegree - g.natDegree < N - g.natDegree by omega)

/-- Exact reversal quotient formula with the actual computed Newton inverse.
The divisor's nonzero constant guard follows from its monicity. -/
theorem reversal_quotient (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hN : g.natDegree < N) (hp : p.degree < (N : WithBot ℕ)) :
    reflect (N - g.natDegree - 1)
      (truncate (N - g.natDegree)
        (reflect (N - 1) p * inverseAt g.reverse (N - g.natDegree))) = p /ₘ g := by
  let L := N - g.natDegree
  let Q := p /ₘ g
  let R := p %ₘ g
  have hL : 0 < L := by dsimp [L]; omega
  have hQdegree : Q.degree < (L : WithBot ℕ) := quotient_support N p g hg hN hp
  have hQnat : Q.natDegree ≤ L - 1 := by
    have h := natDegree_lt_of_support L Q hL hQdegree
    omega
  have hReflectQ : (reflect (L - 1) Q).degree < (L : WithBot ℕ) := reflect_support L Q hL hQdegree
  have hRdegree : R.degree < (g.natDegree : WithBot ℕ) := by
    simpa only [R, degree_eq_natDegree hg.ne_zero] using degree_modByMonic_lt p hg
  have hLow := reflected_low_degree_dvd N g.natDegree R hN hRdegree
  have hProduct : reflect (N - 1) (g * Q) = g.reverse * reflect (L - 1) Q := by
    have hSplit : N - 1 = g.natDegree + (L - 1) := by dsimp [L]; omega
    rw [hSplit]
    exact reflect_mul g Q (le_refl _) hQnat
  have hIdentity := congrArg (reflect (N - 1)) (modByMonic_add_div p g)
  rw [reflect_add, hProduct] at hIdentity
  have hCongruence : X ^ L ∣ reflect (N - 1) p - g.reverse * reflect (L - 1) Q := by
    rw [← hIdentity, add_sub_cancel_right]
    exact hLow
  have hAction := reciprocal_action L g.reverse (inverseAt g.reverse L) (reflect (N - 1) p)
    (reflect (L - 1) Q) (monic_reverse_inverseAt_precision g hg L) hCongruence
  rw [truncate_eq_self L _ hReflectQ] at hAction
  change reflect (L - 1) (truncate L (reflect (N - 1) p * inverseAt g.reverse L)) = Q
  rw [hAction, reflect_reflect]

def monicQuotient (N : ℕ) (p g : K[X]) : K[X] :=
  if g.natDegree < N then
    reflect (N - g.natDegree - 1)
      (truncate (N - g.natDegree)
        (reflect (N - 1) p * inverseAt g.reverse (N - g.natDegree)))
  else 0

def monicRemainder (N : ℕ) (p g : K[X]) : K[X] := p - g * monicQuotient N p g

theorem monicQuotient_eq_actual (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) : monicQuotient N p g = p /ₘ g := by
  unfold monicQuotient
  by_cases hN : g.natDegree < N
  · rw [if_pos hN]
    exact reversal_quotient N p g hg hN hp
  · rw [if_neg hN]
    symm
    apply (divByMonic_eq_zero_iff hg).mpr
    apply hp.trans_le
    rw [degree_eq_natDegree hg.ne_zero]
    exact_mod_cast (show N ≤ g.natDegree by omega)

theorem monicRemainder_eq_actual (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) : monicRemainder N p g = p %ₘ g := by
  rw [monicRemainder, monicQuotient_eq_actual N p g hg hp]
  exact (modByMonic_eq_sub_mul_div (p := p) (q := g)).symm

theorem monic_division_identity (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) :
    monicRemainder N p g + g * monicQuotient N p g = p := by
  rw [monicRemainder_eq_actual N p g hg hp, monicQuotient_eq_actual N p g hg hp]
  exact modByMonic_add_div p g

theorem monic_remainder_degree (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) : (monicRemainder N p g).degree < g.degree := by
  rw [monicRemainder_eq_actual N p g hg hp]
  exact degree_modByMonic_lt p hg

end NLANewtonDivisionAlgebra

end
