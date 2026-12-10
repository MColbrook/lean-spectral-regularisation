module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdPrefixWork

@[expose] public section

/-! Exact Euclidean-prefix lifting with bounded discarded low coefficients.
All divisions below are actual field-polynomial Euclidean divisions. -/

noncomputable section

namespace NLAPolynomialHalfGcdExactLift

open Polynomial NLAPolynomialResultantEuclid NLAPolynomialHalfGcdAlgebra
  NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds
  NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdPrefix

variable {K : Type*} [Field K]

theorem shifted_leading_stable (k d : ℕ) (a e : K[X])
    (ha : a ≠ 0) (hGap : d ≤ a.natDegree)
    (he : e.degree < ((k+d : ℕ) : WithBot ℕ)) :
    (X^k*a+e).natDegree = k+a.natDegree ∧
      (X^k*a+e).leadingCoeff = a.leadingCoeff ∧ X^k*a+e ≠ 0 := by
  have hShift : (X^k*a).degree = ((k+a.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul,degree_X_pow,degree_eq_natDegree ha]
    norm_cast
  have hLow : e.degree < (X^k*a).degree := by
    rw [hShift]
    exact he.trans_le (by exact_mod_cast Nat.add_le_add_left hGap k)
  have hLC : (X^k*a+e).leadingCoeff = a.leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt' hLow,leadingCoeff_mul]
    simp
  refine ⟨?_,hLC,leadingCoeff_ne_zero.mp (hLC ▸ leadingCoeff_ne_zero.mpr ha)⟩
  rw [natDegree_add_eq_left_of_degree_lt hLow,natDegree_X_pow_mul k ha]
  omega

theorem division_unique_of_degree (A B Q R : K[X]) (hB : B ≠ 0)
    (hEq : A = B*Q+R) (hR : R.degree < B.degree) : A/B = Q ∧ A%B = R := by
  have hMod : A%B = R := by
    calc
      A%B = R%B := mod_eq_of_dvd_sub ⟨Q,by rw [hEq]; ring⟩
      _ = R := (mod_eq_self_iff hB).mpr hR
  refine ⟨?_,hMod⟩
  apply mul_left_cancel₀ hB
  have h := EuclideanDomain.div_add_mod A B
  rw [hMod] at h
  linear_combination h + hEq

theorem lifted_error_degree (k d : ℕ) (a b ea eb : K[X]) (hb : b ≠ 0)
    (hea : ea.degree < ((k+d : ℕ) : WithBot ℕ))
    (heb : eb.degree < ((k+d : ℕ) : WithBot ℕ)) :
    (ea-(a/b)*eb).degree < ((k+(d+(a.natDegree-b.natDegree)) : ℕ) : WithBot ℕ) := by
  have hq : (a/b).degree ≤ ((a.natDegree-b.natDegree : ℕ) : WithBot ℕ) := by
    simpa only [field_quotient_natDegree a b hb] using degree_le_natDegree (p := a/b)
  have hp := product_degree_lt_of_le_lt (a.natDegree-b.natDegree) (k+d) (a/b) eb hq heb
  apply sum_degree_lt_count
  · exact hea.trans_le (by exact_mod_cast (show k+d ≤ k+(d+(a.natDegree-b.natDegree)) by omega))
  · simpa only [degree_neg,show (a.natDegree-b.natDegree)+(k+d) = k+(d+(a.natDegree-b.natDegree)) by omega] using hp

theorem lifted_division_step (k d : ℕ) (a b ea eb : K[X])
    (hb : b ≠ 0) (hSafety : d+(a.natDegree-b.natDegree) ≤ b.natDegree)
    (hea : ea.degree < ((k+d : ℕ) : WithBot ℕ))
    (heb : eb.degree < ((k+d : ℕ) : WithBot ℕ)) :
    (X^k*a+ea)/(X^k*b+eb) = a/b ∧
      (X^k*a+ea)%(X^k*b+eb) = X^k*(a%b)+(ea-(a/b)*eb) := by
  have hd : d ≤ b.natDegree := by omega
  have hB := shifted_leading_stable k d b eb hb hd heb
  have hRem : (X^k*(a%b)+(ea-(a/b)*eb)).degree < (X^k*b+eb).degree := by
    rw [degree_eq_natDegree hB.2.2,hB.1]
    apply sum_degree_lt_count
    · have h := product_degree_lt_of_le_lt k b.natDegree (X^k) (a%b) (by simp)
        ((degree_mod_lt a hb).trans_eq (degree_eq_natDegree hb))
      simpa only [Nat.add_comm b.natDegree k] using h
    · exact (lifted_error_degree k d a b ea eb hb hea heb).trans_le
        (by exact_mod_cast Nat.add_le_add_left hSafety k)
  apply division_unique_of_degree _ _ _ _ hB.2.2 _ hRem
  have h : b*(a/b)+(a%b) = a := EuclideanDomain.div_add_mod a b
  linear_combination -X^k*h

theorem partialTransform_exact_lift (k d budget cut : ℕ) (a b ea eb : K[X])
    (hOrder : b.natDegree ≤ a.natDegree)
    (hCut : cut ≤ a.natDegree) (hBudget : d+a.natDegree ≤ budget)
    (hHalf : budget ≤ 2*cut)
    (hea : ea.degree < ((k+d : ℕ) : WithBot ℕ))
    (heb : eb.degree < ((k+d : ℕ) : WithBot ℕ)) :
    partialTransform cut a b =
      partialTransform (k+cut) (X^k*a+ea) (X^k*b+eb) := by
  classical
  have hd : d ≤ cut := by omega
  by_cases hStop : b = 0 ∨ b.natDegree < cut
  · have hLow : eb.degree < ((k+cut : ℕ) : WithBot ℕ) :=
      heb.trans_le (by exact_mod_cast Nat.add_le_add_left hd k)
    have hShift : (X^k*b).degree < ((k+cut : ℕ) : WithBot ℕ) := by
      rcases hStop with hb|hn
      · simp [hb]
      · exact product_degree_lt_of_le_lt k cut (X^k) b (by simp)
          (degree_le_natDegree.trans_lt (by exact_mod_cast hn))
    rw [partialTransform_of_degree_lt cut a b ((stop_iff_degree_lt cut b).mp hStop),
      partialTransform_of_degree_lt (k+cut) _ _ (sum_degree_lt_count _ _ _ hShift hLow)]
  · have hb : b ≠ 0 := by intro hb; exact hStop (Or.inl hb)
    have hcb : cut ≤ b.natDegree := by omega
    have hSafety : d+(a.natDegree-b.natDegree) ≤ b.natDegree := by omega
    have hStep := lifted_division_step k d a b ea eb hb hSafety hea heb
    have hB := shifted_leading_stable k d b eb hb (by omega) heb
    have hFullStop : ¬ (X^k*b+eb = 0 ∨ (X^k*b+eb).natDegree < k+cut) := by
      rw [hB.1]
      exact not_or.mpr ⟨hB.2.2,by omega⟩
    have hHigh : partialTransform cut a b =
        compose (partialTransform cut b (a%b)) (step (a/b)) := by
      rw [partialTransform]
      simp only [dite_eq_right hStop]
    have hFull : partialTransform (k+cut) (X^k*a+ea) (X^k*b+eb) =
        compose (partialTransform (k+cut) (X^k*b+eb) ((X^k*a+ea)%(X^k*b+eb)))
          (step ((X^k*a+ea)/(X^k*b+eb))) := by
      rw [partialTransform]
      simp only [dite_eq_right hFullStop]
    have hRec := partialTransform_exact_lift k (d+(a.natDegree-b.natDegree)) budget cut
      b (a%b) eb (ea-(a/b)*eb) (remainder_natDegree_le_divisor a b hb) hcb
      (by omega) hHalf
      (heb.trans_le (by exact_mod_cast (show k+d ≤ k+(d+(a.natDegree-b.natDegree)) by omega)))
      (lifted_error_degree k d a b ea eb hb hea heb)
    rw [hHigh,hFull,hStep.1,hStep.2,←hRec]
termination_by pairRank b
decreasing_by exact pairRank_mod_lt _ _ (by intro hb; exact hStop (Or.inl hb))

theorem computed_partial_high_exact (k cut : ℕ) (f g : K[X])
    (hOrder : g.natDegree ≤ f.natDegree)
    (hCut : cut ≤ f.natDegree-k) (hHalf : f.natDegree-k ≤ 2*cut) :
    partialTransform cut (highPart k f) (highPart k g) = partialTransform (k+cut) f g := by
  have h := partialTransform_exact_lift k 0 (f.natDegree-k) cut
    (highPart k f) (highPart k g) (NLANewtonReciprocal.truncate k f) (NLANewtonReciprocal.truncate k g)
    (by simpa only [highPart_natDegree] using Nat.sub_le_sub_right hOrder k)
    (by simpa only [highPart_natDegree] using hCut)
    (by simp only [zero_add,highPart_natDegree,le_refl]) hHalf
    (by simpa only [Nat.add_zero] using NLANewtonReciprocal.truncate_degree k f)
    (by simpa only [Nat.add_zero] using NLANewtonReciprocal.truncate_degree k g)
  have hF : X^k*highPart k f+NLANewtonReciprocal.truncate k f = f := by
    rw [add_comm]
    exact (split_low_high k f).symm
  have hG : X^k*highPart k g+NLANewtonReciprocal.truncate k g = g := by
    rw [add_comm]
    exact (split_low_high k g).symm
  simpa only [hF,hG] using h

end NLAPolynomialHalfGcdExactLift

end
