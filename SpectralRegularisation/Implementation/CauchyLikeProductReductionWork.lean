module

public import SpectralRegularisation.Implementation.CauchyLikePolynomialReductionWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLACauchyPolynomialReduction
open Polynomial Matrix
open scoped BigOperators Classical
variable {K : Type*} [Field K] {n w r : ℕ}

/-- Scalar expansion is only a correctness identity. It is not the proposed
implementation; executing all of these sums independently would lose the
target dependence on displacement width. -/
theorem product_entry_as_weighted_sums (a b : Fin n → K) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) (i : Fin n) (k : Fin r) :
    (A*B) i k=∑ l,U i l*(∑ j,(a i-b j)⁻¹*V l j*B j k) := by
  calc
    _ = ∑ j,((∑ l,U i l*V l j)/(a i-b j))*B j k := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [entry_eq_generator_div a b hApart A U V hDisp i j,Matrix.mul_apply]
    _ = ∑ l,∑ j,U i l*((a i-b j)⁻¹*V l j*B j k) := by
      simp_rw [div_eq_mul_inv,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [Finset.mul_sum]

/-- Exact specialization of the BJMS2017 batched modular-sum reduction to
linear-factor/Cauchy-like displacement. Every polynomial here is explicitly
constructed from the ordinary node/generator/RHS values. -/
theorem modularSum_eval_equals_product (a b : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) (i : Fin n) (k : Fin r) :
    (modularSum a b U V B k).eval (a i)=(nodePolynomial b).eval (a i)*(A*B) i k := by
  rw [product_entry_as_weighted_sums a b hApart A U V B hDisp i k]
  simp only [modularSum,Polynomial.eval_finsetSum,Polynomial.eval_mul,leftPolynomial,
    interpolation_eval a ha]
  simp_rw [weightedRemainder_eval b hb V B _ k (a i) (hApart i)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Both divisions used by the Cauchy formula have proved nonzero
denominators. The empty matrix and zero displacement width are included. -/
theorem product_entry_from_modular_sum (a b : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) (i : Fin n) (k : Fin r) :
    (A*B) i k=(modularSum a b U V B k).eval (a i)/(nodePolynomial b).eval (a i) := by
  apply (eq_div_iff (nodePolynomial_eval_ne_zero a b hApart i)).2
  calc
    _ = (nodePolynomial b).eval (a i)*(A*B) i k := mul_comm _ _
    _ = _ := (modularSum_eval_equals_product a b ha hb hApart A U V B hDisp i k).symm

theorem product_eq_modular_evaluation (a b : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j,a i≠b j)
    (A : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) (B : Matrix (Fin n) (Fin r) K)
    (hDisp : diagonal a*A-A*diagonal b=U*V) :
    A*B=(fun i k => (modularSum a b U V B k).eval (a i)/(nodePolynomial b).eval (a i)) := by
  funext i k
  exact product_entry_from_modular_sum a b ha hb hApart A U V B hDisp i k

end NLACauchyPolynomialReduction

