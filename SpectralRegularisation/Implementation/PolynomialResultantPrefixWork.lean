module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdExactLiftWork

@[expose] public section

/-! Normalized scalar resultant factors of actual Euclidean prefixes.
The reference factor is an algebraic specification, not a fast program. -/

noncomputable section

namespace NLAPolynomialResultantPrefix

open Polynomial NLAPolynomialResultantEuclid NLAPolynomialHalfGcdAlgebra
  NLAPolynomialHalfGcdPrefix NLAPolynomialHalfGcdLeading

variable {K : Type*} [Field K]

def prefixWeight (cut : ℕ) (f g : K[X]) : K := by
  classical
  exact if _h : g = 0 ∨ g.natDegree < cut then 1 else
    ((-1)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree)*
      prefixWeight cut g (f%g)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; exact _h (Or.inl hg))

theorem prefixWeight_of_degree_lt (cut : ℕ) (f g : K[X])
    (h : g.degree < (cut : WithBot ℕ)) : prefixWeight cut f g = 1 := by
  classical
  rw [prefixWeight]
  exact dite_eq_left ((stop_iff_degree_lt cut g).mpr h)

theorem prefixWeight_ne_zero (cut : ℕ) (f g : K[X]) (hf : f ≠ 0) :
    prefixWeight cut f g ≠ 0 := by
  classical
  rw [prefixWeight]
  split_ifs with h
  · exact one_ne_zero
  · have hg : g ≠ 0 := by intro hg; exact h (Or.inl hg)
    exact mul_ne_zero (div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg)))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))) (prefixWeight_ne_zero cut g (f%g) hg)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; exact h (Or.inl hg))

theorem prefixWeight_composition (small big : ℕ) (hOrder : small ≤ big) (f g : K[X]) :
    prefixWeight small f g = prefixWeight big f g *
      prefixWeight small (act (partialTransform big f g) f g).1
        (act (partialTransform big f g) f g).2 := by
  classical
  by_cases hBig : g = 0 ∨ g.natDegree < big
  · have hW : prefixWeight big f g = 1 := by rw [prefixWeight]; exact dite_eq_left hBig
    have hT : partialTransform big f g = identity := by rw [partialTransform]; exact dite_eq_left hBig
    rw [hW,hT,act_identity,one_mul]
  · have hSmall : ¬ (g = 0 ∨ g.natDegree < small) := by
      rintro (hg|hDegree)
      · exact hBig (Or.inl hg)
      · exact hBig (Or.inr (hDegree.trans_le hOrder))
    have hWB : prefixWeight big f g =
        ((-1)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree)*
          prefixWeight big g (f%g) := by rw [prefixWeight]; exact dite_eq_right hBig
    have hWS : prefixWeight small f g =
        ((-1)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree)*
          prefixWeight small g (f%g) := by rw [prefixWeight]; exact dite_eq_right hSmall
    have hT : partialTransform big f g = compose (partialTransform big g (f%g)) (step (f/g)) := by
      rw [partialTransform]; exact dite_eq_right hBig
    rw [hWB,hWS,hT,act_compose,act_division_step,
      prefixWeight_composition small big hOrder g (f%g),mul_assoc]
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; exact hBig (Or.inl hg))

theorem resultant_prefix_identity (cut : ℕ) (f g : K[X]) (hf : f ≠ 0) :
    standardResultant f g * (act (partialTransform cut f g) f g).1.leadingCoeff^
        (act (partialTransform cut f g) f g).2.natDegree =
      prefixWeight cut f g * f.leadingCoeff^g.natDegree *
        standardResultant (act (partialTransform cut f g) f g).1
          (act (partialTransform cut f g) f g).2 := by
  classical
  rw [prefixWeight,partialTransform]
  split_ifs with h
  · rw [act_identity]
    ring
  · have hg : g ≠ 0 := by intro hg; exact h (Or.inl hg)
    rw [act_compose,act_division_step]
    have ih := resultant_prefix_identity cut g (f%g) hg
    have hDeg := field_remainder_natDegree_le f g
    have hPow : g.leadingCoeff^(f.natDegree-(f%g).natDegree)*g.leadingCoeff^(f%g).natDegree =
        g.leadingCoeff^f.natDegree := by rw [←pow_add,Nat.sub_add_cancel hDeg]
    rw [standardResultant_euclidean_step f g hg]
    have hLC : f.leadingCoeff^g.natDegree ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)
    let out := act (partialTransform cut g (f%g)) g (f%g)
    change (-1:K)^(f.natDegree*g.natDegree)*g.leadingCoeff^(f.natDegree-(f%g).natDegree)*
        standardResultant g (f%g)*out.1.leadingCoeff^out.2.natDegree =
      (((-1:K)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree)*
        prefixWeight cut g (f%g))*f.leadingCoeff^g.natDegree*standardResultant out.1 out.2
    calc
      _ = (-1:K)^(f.natDegree*g.natDegree)*g.leadingCoeff^(f.natDegree-(f%g).natDegree)*
          (standardResultant g (f%g)*out.1.leadingCoeff^out.2.natDegree) := by ring
      _ = (-1:K)^(f.natDegree*g.natDegree)*g.leadingCoeff^(f.natDegree-(f%g).natDegree)*
          (prefixWeight cut g (f%g)*g.leadingCoeff^(f%g).natDegree*standardResultant out.1 out.2) := by rw [ih]
      _ = (-1:K)^(f.natDegree*g.natDegree)*
          (g.leadingCoeff^(f.natDegree-(f%g).natDegree)*g.leadingCoeff^(f%g).natDegree)*
          prefixWeight cut g (f%g)*standardResultant out.1 out.2 := by ring
      _ = (-1:K)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree*
          prefixWeight cut g (f%g)*standardResultant out.1 out.2 := by rw [hPow]
      _ = _ := by field_simp
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; exact h (Or.inl hg))

theorem resultant_prefix_quotient (cut : ℕ) (f g : K[X]) (hf : f ≠ 0) :
    standardResultant f g =
      prefixWeight cut f g * f.leadingCoeff^g.natDegree /
        (act (partialTransform cut f g) f g).1.leadingCoeff^
          (act (partialTransform cut f g) f g).2.natDegree *
        standardResultant (act (partialTransform cut f g) f g).1
          (act (partialTransform cut f g) f g).2 := by
  have hLC : (act (partialTransform cut f g) f g).1.leadingCoeff^
      (act (partialTransform cut f g) f g).2.natDegree ≠ 0 :=
    pow_ne_zero _ (leadingCoeff_ne_zero.mpr (partial_first_ne_zero cut f g hf))
  have h := (eq_div_iff hLC).mpr (resultant_prefix_identity cut f g hf)
  simpa only [div_mul_eq_mul_div] using h

theorem resultant_zero_cut (f g : K[X]) (hf : f ≠ 0) :
    standardResultant f g = prefixWeight 0 f g * f.leadingCoeff^g.natDegree *
      (0:K)^(act (partialTransform 0 f g) f g).1.natDegree := by
  have hStop : (act (partialTransform 0 f g) f g).2 = 0 :=
    (partialTransform_stops 0 f g).resolve_right (Nat.not_lt_zero _)
  have h := resultant_prefix_quotient 0 f g hf
  rw [hStop,natDegree_zero,pow_zero,div_one,standardResultant_zero_right] at h
  exact h

end NLAPolynomialResultantPrefix

end
