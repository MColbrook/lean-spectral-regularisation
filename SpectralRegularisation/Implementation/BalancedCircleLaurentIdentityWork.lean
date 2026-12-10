module

public import SpectralRegularisation.Implementation.BrentKungLaurentAlgebraWork
public import SpectralRegularisation.Implementation.BalancedCirclePowerWeightWork

@[expose] public section

/-! The manuscript's weighted Laurent coefficient is an ordinary coefficient
of the existing computed Laurent row. Roots are ghost occurrence indices,
with no distinctness or child-root-table premise. The inverse relation below
is the genuine algebraic postcondition of the executed GCD client; deriving
its ordinary input array is a separate controller obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedCircleLaurentIdentity
open Polynomial NLABrentKungTraceFunctional NLABrentKungLaurentAlgebra
open NLABalancedCirclePowerWeight
open scoped BigOperators

theorem eval_mod_at_root {K : Type*} [Field K] (S P : K[X]) (z : K)
    (hz : S.IsRoot z) : (P%S).eval z=P.eval z := by
  rw [EuclideanDomain.mod_eq_sub_mul_div,Polynomial.eval_sub,
    Polynomial.eval_mul,hz,zero_mul,sub_zero]

theorem inverse_remainder_eval {K : Type*} [Field K] (S h : K[X]) (N : ℕ)
    (hInverse : S∣((1+X^N)%S)*h-1) (z : K) (hz : S.IsRoot z) :
    h.eval z=1/(1+z^N) := by
  obtain ⟨q,hq⟩:=hInverse
  have hZero : (((1+X^N)%S)*h-1).eval z=0 := by
    rw [hq,Polynomial.eval_mul,hz,zero_mul]
  have hMod:=eval_mod_at_root S (1+X^N) z hz
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X] at hMod
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_one,hMod] at hZero
  have hUnit : (1+z^N)*h.eval z=1 := sub_eq_zero.mp hZero
  have hNe : 1+z^N≠0 := by
    intro hn
    rw [hn,zero_mul] at hUnit
    exact zero_ne_one hUnit
  apply (eq_div_iff hNe).2
  simpa only [mul_comm] using hUnit

theorem weighted_laurent_coefficient {m : ℕ} (roots : Fin m→ℂ) (N j : ℕ)
    (hj : j < m) (h : ℂ[X])
    (hInverse : rootPolynomial roots∣((1+X^N)%(rootPolynomial roots))*h-1) :
    (laurentRow m (((rootPolynomial roots).derivative*h)%(rootPolynomial roots))
      (rootPolynomial roots)).coeff j=∑ i,weightedPower (roots i) N j := by
  have hm : 0 < m := by omega
  have hDegree : (X^j:ℂ[X]).degree < (m:WithBot ℕ) := by
    apply (Polynomial.degree_lt_iff_coeff_zero (X^j:ℂ[X]) m).2
    intro n hn
    have hne : j≠n := by omega
    simp [Polynomial.coeff_X_pow,hne,Ne.symm hne]
  have hPair:=traceFunctional_pairing m (X^j) h (rootPolynomial roots) hm
    (rootPolynomial_monic roots) (rootPolynomial_natDegree roots) hDegree
  have hTop : traceFunctional (rootPolynomial roots) ((X^j)*h)=
      (laurentRow m (((rootPolynomial roots).derivative*h)%(rootPolynomial roots))
        (rootPolynomial roots)).coeff j := by
    simpa only [Polynomial.coeff_X_pow,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_range,if_pos hj] using hPair
  rw [←hTop,traceFunctional_rootPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  have hz : (rootPolynomial roots).IsRoot (roots i) := by
    change (rootPolynomial roots).eval (roots i)=0
    simp only [rootPolynomial,Polynomial.eval_prod,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    inverse_remainder_eval (rootPolynomial roots) h N hInverse (roots i) hz]
  simp only [weightedPower,div_eq_mul_inv,one_mul]

theorem weighted_laurent_error {m : ℕ} (roots : Fin m→ℂ) (inside : Finset (Fin m))
    (N j : ℕ) (hj : j < m) (hN : m ≤ N) (h : ℂ[X])
    (hInverse : rootPolynomial roots∣((1+X^N)%(rootPolynomial roots))*h-1)
    (hInside : ∀ i∈inside,‖roots i‖≤1 ∧ ‖roots i‖^N≤(1:ℝ)/2)
    (hOutside : ∀ i : Fin m,i∉inside → 1≤‖roots i‖ ∧ 2≤‖roots i‖^N) :
    ‖(laurentRow m (((rootPolynomial roots).derivative*h)%(rootPolynomial roots))
      (rootPolynomial roots)).coeff j-
      ∑ i,if i∈inside then (roots i)^j else 0‖≤
      ∑ i,if i∈inside then 2*‖roots i‖^N else 2/(‖roots i‖^(N-j)) := by
  rw [weighted_laurent_coefficient roots N j hj h hInverse,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i∈inside
  · simp only [if_pos hi]
    exact inner_weight_error (roots i) N j (hInside i hi).1 (hInside i hi).2
  · simp only [if_neg hi,sub_zero]
    exact outer_weight_bound (roots i) N j (hOutside i hi).1 (by omega) (hOutside i hi).2

end NLABalancedCircleLaurentIdentity
end
