module

public import SpectralRegularisation.Implementation.BatchedWeightedReversalWork

@[expose] public section

/-! Exact zero-padding for the general-modulus modular sum. Multiplying V
and the monic modulus by the SAME X-power preserves every quotient and
shifts every remainder. Thus a dyadic truncation order can be chosen without
supplying a power-of-two size or a modular-product witness. The final shift
is removed by monic division, not by evaluating at nonzero nodes. No RAM or
operation-count assertion is made by these algebraic padding identities. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedModularPadding
open Polynomial Matrix NLABatchedPolynomialSplit
open scoped BigOperators Classical

variable {K : Type*} [Field K] {α β : ℕ}

theorem shifted_division (d : ℕ) (p Q : K[X]) (hQ : Q.Monic) :
    (X^d*p) /ₘ (X^d*Q)=p /ₘ Q ∧
      (X^d*p) %ₘ (X^d*Q)=X^d*(p %ₘ Q) := by
  have hRem : (p %ₘ Q).degree<Q.natDegree := by
    simpa only [Polynomial.degree_eq_natDegree hQ.ne_zero] using
      Polynomial.degree_modByMonic_lt p hQ
  have hDegree : (X^d*(p %ₘ Q)).degree<(X^d*Q).degree := by
    have h := degree_shift_lt_add (p %ₘ Q) d Q.natDegree hRem
    simpa only [Polynomial.degree_mul,Polynomial.degree_X_pow,
      Polynomial.degree_eq_natDegree hQ.ne_zero,Nat.cast_add] using h
  apply Polynomial.div_modByMonic_unique _ _ ((Polynomial.monic_X_pow d).mul hQ)
  refine ⟨?_,hDegree⟩
  calc
    X^d*(p %ₘ Q)+(X^d*Q)*(p /ₘ Q)=X^d*(p %ₘ Q+Q*(p /ₘ Q)) := by ring
    _ = X^d*p := by rw [Polynomial.modByMonic_add_div]

theorem shifted_product_remainder (d : ℕ) (v w Q : K[X]) (hQ : Q.Monic) :
    (X^d*v*w) %ₘ (X^d*Q)=X^d*((v*w) %ₘ Q) := by
  rw [mul_assoc]
  exact (shifted_division d (v*w) Q hQ).2

theorem weighted_shifted_remainders (d : ℕ) (Q : K[X])
    (U V : Fin α → K[X]) (W : Fin β → K[X]) (hQ : Q.Monic) :
    (fun j => ∑ l,U l*((X^d*V l*W j) %ₘ (X^d*Q)))=
      (fun j => X^d*(∑ l,U l*((V l*W j) %ₘ Q))) := by
  funext j
  simp_rw [shifted_product_remainder d _ _ Q hQ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem remove_padding (d : ℕ) (Q : K[X])
    (U V : Fin α → K[X]) (W : Fin β → K[X]) (hQ : Q.Monic) (j : Fin β) :
    (∑ l,U l*((X^d*V l*W j) %ₘ (X^d*Q))) /ₘ X^d=
      ∑ l,U l*((V l*W j) %ₘ Q) := by
  have h := congrFun (weighted_shifted_remainders d Q U V W hQ) j
  rw [h]
  exact Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow d)

theorem padded_degree (n N : ℕ) (hN : n≤N) (p : K[X]) (hp : p.degree<n) :
    (X^(N-n)*p).degree < (N : WithBot ℕ) := by
  have h := degree_shift_lt_add p (N-n) n hp
  simpa only [Nat.sub_add_cancel hN] using h

theorem padded_modulus (n N : ℕ) (hN : n≤N) (Q : K[X])
    (hQ : Q.Monic) (hDegree : Q.natDegree=n) :
    (X^(N-n)*Q).Monic ∧ (X^(N-n)*Q).natDegree=N := by
  refine ⟨(Polynomial.monic_X_pow _).mul hQ,?_⟩
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow (N-n)).ne_zero hQ.ne_zero,
    Polynomial.natDegree_X_pow,hDegree,Nat.sub_add_cancel hN]

def paddedOrder (n : ℕ) : ℕ := NLANewtonDivisionAlgebra.dyadicOrder (n-1)+1

theorem paddedOrder_ge (n : ℕ) : n≤paddedOrder n := by
  have h := NLANewtonDivisionAlgebra.le_dyadicOrder (n-1)
  dsimp only [paddedOrder]
  omega

theorem paddedOrder_ge_two (n : ℕ) : 2≤paddedOrder n := by
  have h := NLANewtonDivisionAlgebra.dyadicOrder_positive (n-1)
  dsimp only [paddedOrder]
  omega

theorem paddedOrder_lt (n : ℕ) : paddedOrder n<2*max 1 (n-1)+1 := by
  exact Nat.add_lt_add_right (NLANewtonDivisionAlgebra.dyadicOrder_lt_twice (n-1)) 1

end NLABatchedModularPadding
