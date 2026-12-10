module

public import SpectralRegularisation.Implementation.NewtonDivisionAlgebraWork

@[expose] public section

/-! Algebra required by the actual array Newton-division client: computed
reciprocals of sufficient precision, finite reversed product prefixes and
the final ordinary linear remainder update. No backend or cost is assumed
in these field identities. -/

noncomputable section

namespace NLANewtonDivisionRefinement

open Polynomial NLANewtonReciprocal NLANewtonDivisionAlgebra

variable {K : Type*} [Field K]

theorem truncate_product_right (n : ℕ) (p q : K[X]) :
    truncate n (p*q) = truncate n (p*truncate n q) := by
  rw [mul_comm p, truncate_product_left, mul_comm (truncate n q) p]

theorem reciprocal_prefix_eq_inverseAt (n : ℕ) (f h : K[X]) (hf0 : f.coeff 0 ≠ 0)
    (hh : ReciprocalPrecision n f h) : truncate n h = inverseAt f n := by
  have hi := inverseAt_precision f n hf0
  have h := reciprocal_action n f h 1 (inverseAt f n) hh hi
  simpa only [one_mul, truncate_eq_self n _ (inverseAt_degree f n)] using h

theorem quotient_from_reciprocal_precision (N : ℕ) (p g h : K[X]) (hg : g.Monic)
    (hN : g.natDegree < N) (hp : p.degree < (N : WithBot ℕ))
    (hh : ReciprocalPrecision (N-g.natDegree) g.reverse h) :
    reflect (N-g.natDegree-1) (truncate (N-g.natDegree) (reflect (N-1) p*h)) = p /ₘ g := by
  have hGuard : g.reverse.coeff 0 ≠ 0 := by rw [monic_reverse_constant g hg]; exact one_ne_zero
  have hCanonical := reciprocal_prefix_eq_inverseAt (N-g.natDegree) g.reverse h hGuard hh
  have hProduct : truncate (N-g.natDegree) (reflect (N-1) p*h) =
      truncate (N-g.natDegree) (reflect (N-1) p*inverseAt g.reverse (N-g.natDegree)) := by
    rw [truncate_product_right (N-g.natDegree) (reflect (N-1) p) h, hCanonical]
  rw [hProduct]
  exact reversal_quotient N p g hg hN hp

/-- The descending-read array program sees only a finite prefix. This
identity shows that its actual output agrees with reflecting that prefix,
even when the untruncated product has higher coefficients. -/
theorem reflected_prefix (n : ℕ) (p : K[X]) :
    truncate n (reflect (n-1) p) = reflect (n-1) (truncate n p) := by
  by_cases hn : n = 0
  · subst n
    simp [truncate_zero_count]
  · ext i
    by_cases hi : i < n
    · rw [truncate_coeff_below n _ i hi]
      simp only [coeff_reflect]
      rw [revAt_le (by omega : i ≤ n-1), truncate_coeff_below n p (n-1-i) (by omega)]
    · have hge : n ≤ i := by omega
      rw [truncate_coeff_above n _ i hge, coeff_reflect,
        revAt_eq_self_of_lt (by omega : n-1 < i), truncate_coeff_above n p i hge]

theorem array_reverse_product_eq_quotient (N : ℕ) (p g h : K[X]) (hg : g.Monic)
    (hN : g.natDegree < N) (hp : p.degree < (N : WithBot ℕ))
    (hh : ReciprocalPrecision (N-g.natDegree) g.reverse h) :
    truncate (N-g.natDegree) (reflect (N-g.natDegree-1) (reflect (N-1) p*h)) = p /ₘ g := by
  rw [reflected_prefix]
  exact quotient_from_reciprocal_precision N p g h hg hN hp hh

/-- Only the first N coefficients of the second product are needed by the
ordinary remainder AXPY. Its entire higher tail is actually zero. -/
theorem product_quotient_support (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hN : g.natDegree < N) (hp : p.degree < (N : WithBot ℕ)) :
    (g*(p /ₘ g)).degree < (N : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have hpc := (degree_lt_iff_coeff_zero p N).mp hp i hi
  have hR : (p %ₘ g).degree < (N : WithBot ℕ) := by
    have hr := degree_modByMonic_lt p hg
    rw [degree_eq_natDegree hg.ne_zero] at hr
    exact hr.trans (by exact_mod_cast hN)
  have hrc := (degree_lt_iff_coeff_zero (p %ₘ g) N).mp hR i hi
  have hc := congrArg (fun a : K[X] => a.coeff i) (modByMonic_add_div p g)
  simpa only [coeff_add, hpc, hrc, zero_add] using hc

theorem remainder_linear_update (p g : K[X]) :
    p+(-1)*(g*(p /ₘ g)) = p %ₘ g := by
  rw [modByMonic_eq_sub_mul_div]
  ring

theorem low_count_division (N : ℕ) (p g : K[X]) (hg : g.Monic)
    (hN : N ≤ g.natDegree) (hp : p.degree < (N : WithBot ℕ)) :
    p /ₘ g = 0 ∧ p %ₘ g = p := by
  have hQ : p /ₘ g = 0 := (divByMonic_eq_zero_iff hg).mpr (hp.trans_le (by
    rw [degree_eq_natDegree hg.ne_zero]
    exact_mod_cast hN))
  refine ⟨hQ, ?_⟩
  rw [modByMonic_eq_sub_mul_div, hQ, mul_zero, sub_zero]

end NLANewtonDivisionRefinement

end
