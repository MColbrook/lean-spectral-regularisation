module

public import SpectralRegularisation.Implementation.PolynomialResultantPrefixWork

@[expose] public section

/-! Scalar corrections for lifting normalized resultant weights through
discarded low coefficients. No resultant or local-factor oracle. -/

noncomputable section

namespace NLAPolynomialResultantLift

open Polynomial NLAPolynomialResultantEuclid NLAPolynomialHalfGcdAlgebra
  NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
  NLAPolynomialHalfGcdPrefix NLAPolynomialHalfGcdExactLift
  NLAPolynomialResultantPrefix

variable {K : Type*} [Field K]

theorem sign_shift_collect (k a b c : ℕ) :
    (-1:K)^((k+a)*(k+b))*(-1:K)^(k*(b+c)) =
      (-1:K)^(a*b)*(-1:K)^(k*(a+c))*(-1:K)^(k*k) := by
  have hEven : (-1:K)^(2*(k*b)) = 1 := by rw [pow_mul]; norm_num
  calc
    _ = (-1:K)^((a*b+k*(a+c)+k*k)+2*(k*b)) := by
      rw [←pow_add]
      congr 1
      ring
    _ = _ := by rw [pow_add,hEven,mul_one,pow_add,pow_add]

theorem lifted_step_weight (k a b c : ℕ) (A B C delta w : K) (hA : A ≠ 0) (hB : B ≠ 0) :
    (((-1:K)^((k+a)*(k+b))*B^(k+a)/A^(k+b)) *
      ((-1:K)^(k*(b+c))*delta^(k*k)*(C/B)^k*w)) =
    ((-1:K)^(k*(a+c))*(delta*(-1))^(k*k)*(C/A)^k) *
      (((-1:K)^(a*b)*B^a/A^b)*w) := by
  calc
    _ = ((-1:K)^((k+a)*(k+b))*(-1:K)^(k*(b+c)))*
        delta^(k*k)*C^k*B^a/(A^k*A^b)*w := by
      simp only [pow_add,div_pow]
      field_simp

    _ = ((-1:K)^(a*b)*(-1:K)^(k*(a+c))*(-1:K)^(k*k))*
        delta^(k*k)*C^k*B^a/(A^k*A^b)*w := by rw [sign_shift_collect]
    _ = _ := by
      simp only [mul_pow,div_pow]
      field_simp

theorem prefixWeight_exact_lift (k d budget cut : ℕ) (a b ea eb : K[X])
    (ha : a ≠ 0) (hOrder : b.natDegree ≤ a.natDegree)
    (hCut : cut ≤ a.natDegree) (hBudget : d+a.natDegree ≤ budget)
    (hHalf : budget ≤ 2*cut)
    (hea : ea.degree < ((k+d : ℕ) : WithBot ℕ))
    (heb : eb.degree < ((k+d : ℕ) : WithBot ℕ)) :
    prefixWeight (k+cut) (X^k*a+ea) (X^k*b+eb) =
      ((-1:K)^(k*(a.natDegree+(act (partialTransform cut a b) a b).1.natDegree))*
        (determinant (partialTransform cut a b)).coeff 0^(k*k)*
        ((act (partialTransform cut a b) a b).1.leadingCoeff/a.leadingCoeff)^k)*
      prefixWeight cut a b := by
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
    have hDegree : (X^k*b+eb).degree < ((k+cut : ℕ) : WithBot ℕ) :=
      NLAPolynomialHalfGcdLift.sum_degree_lt_count _ _ _ hShift hLow
    have hWeight : prefixWeight cut a b = 1 :=
      prefixWeight_of_degree_lt cut a b ((stop_iff_degree_lt cut b).mp hStop)
    have hT : partialTransform cut a b = identity :=
      partialTransform_of_degree_lt cut a b ((stop_iff_degree_lt cut b).mp hStop)
    rw [prefixWeight_of_degree_lt (k+cut) _ _ hDegree,hWeight,hT,act_identity,determinant_identity]
    have hEven : (-1:K)^(k*(a.natDegree+a.natDegree)) = 1 := by
      rw [show k*(a.natDegree+a.natDegree) = 2*(k*a.natDegree) by ring,pow_mul]
      norm_num
    simp [hEven,div_self (leadingCoeff_ne_zero.mpr ha)]
  · have hb : b ≠ 0 := by intro hb; exact hStop (Or.inl hb)
    have hcb : cut ≤ b.natDegree := by omega
    have hSafety : d+(a.natDegree-b.natDegree) ≤ b.natDegree := by omega
    have hA := shifted_leading_stable k d a ea ha (by omega) hea
    have hB := shifted_leading_stable k d b eb hb (by omega) heb
    have hStep := lifted_division_step k d a b ea eb hb hSafety hea heb
    have hFullStop : ¬ (X^k*b+eb = 0 ∨ (X^k*b+eb).natDegree < k+cut) := by
      rw [hB.1]
      exact not_or.mpr ⟨hB.2.2,by omega⟩
    have hRec := prefixWeight_exact_lift k (d+(a.natDegree-b.natDegree)) budget cut
      b (a%b) eb (ea-(a/b)*eb) hb (remainder_natDegree_le_divisor a b hb) hcb
      (by omega) hHalf
      (heb.trans_le (by exact_mod_cast (show k+d ≤ k+(d+(a.natDegree-b.natDegree)) by omega)))
      (lifted_error_degree k d a b ea eb hb hea heb)
    have hT : partialTransform cut a b = compose (partialTransform cut b (a%b)) (step (a/b)) := by
      rw [partialTransform]; exact dite_eq_right hStop
    have hWH : prefixWeight cut a b =
        ((-1)^(a.natDegree*b.natDegree)*b.leadingCoeff^a.natDegree/a.leadingCoeff^b.natDegree)*
          prefixWeight cut b (a%b) := by rw [prefixWeight]; exact dite_eq_right hStop
    have hWF : prefixWeight (k+cut) (X^k*a+ea) (X^k*b+eb) =
        ((-1)^((X^k*a+ea).natDegree*(X^k*b+eb).natDegree)*
          (X^k*b+eb).leadingCoeff^(X^k*a+ea).natDegree/
          (X^k*a+ea).leadingCoeff^(X^k*b+eb).natDegree)*
          prefixWeight (k+cut) (X^k*b+eb) ((X^k*a+ea)%(X^k*b+eb)) := by
      rw [prefixWeight]; exact dite_eq_right hFullStop
    rw [hWH,hWF,hA.1,hB.1,hA.2.1,hB.2.1,hStep.2,hRec,hT,
      act_compose,act_division_step,determinant_compose,determinant_step]
    simp only [mul_coeff_zero,coeff_neg,coeff_one,ite_true]
    exact lifted_step_weight k a.natDegree b.natDegree
      (act (partialTransform cut b (a%b)) b (a%b)).1.natDegree
      a.leadingCoeff b.leadingCoeff (act (partialTransform cut b (a%b)) b (a%b)).1.leadingCoeff
      ((determinant (partialTransform cut b (a%b))).coeff 0) (prefixWeight cut b (a%b))
      (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
termination_by pairRank b
decreasing_by exact pairRank_mod_lt _ _ (by intro hb; exact hStop (Or.inl hb))
theorem computed_prefixWeight_high_lift (k cut : ℕ) (f g : K[X])
    (hf : f ≠ 0) (hk : k ≤ f.natDegree) (hOrder : g.natDegree ≤ f.natDegree)
    (hCut : cut ≤ f.natDegree-k) (hHalf : f.natDegree-k ≤ 2*cut) :
    let a := highPart k f
    let b := highPart k g
    let T := partialTransform cut a b
    prefixWeight (k+cut) f g =
      ((-1:K)^(k*(a.natDegree+(act T a b).1.natDegree))*
        (determinant T).coeff 0^(k*k)*((act T a b).1.leadingCoeff/a.leadingCoeff)^k)*
      prefixWeight cut a b := by
  dsimp only
  have h := prefixWeight_exact_lift k 0 (f.natDegree-k) cut
    (highPart k f) (highPart k g) (NLANewtonReciprocal.truncate k f) (NLANewtonReciprocal.truncate k g)
    (highPart_ne_zero k f hf hk)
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

end NLAPolynomialResultantLift

end
