module

/- Exact finite convolution identity for the actual fast translation plan.
   Reuses the attributed Taylor/Hasse/factorial algebra, with no supplied
   convolution coefficients or analytic operation as a machine primitive. -/
public import SpectralRegularisation.Implementation.TaylorFactorialAlgebraWork

@[expose] public section

noncomputable section
namespace NLATaylorConvolutionAlgebra
open Polynomial NLATaylorFactorialAlgebra
open scoped BigOperators

def weightedReverse (m : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (m+1), monomial (m-i) (p.coeff i*factorialScalar i)

def exponentialPrefix (m : ℕ) (c : ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (m+1), monomial i (exponentialCoeff c i)

theorem exponentialPrefix_coeff (m i : ℕ) (c : ℂ) :
    (exponentialPrefix m c).coeff i=if i ≤ m then exponentialCoeff c i else 0 := by
  classical
  simp [exponentialPrefix,finsetSum_coeff,coeff_monomial]

theorem weightedReverse_coeff (m j : ℕ) (p : ℂ[X]) (hj : j ≤ m) :
    (weightedReverse m p).coeff j=p.coeff (m-j)*factorialScalar (m-j) := by
  classical
  rw [weightedReverse,finsetSum_coeff]
  rw [Finset.sum_eq_single (m-j)]
  · rw [coeff_monomial,ite_eq_left (by omega : m-(m-j)=j)]
  · intro i hi hne
    rw [coeff_monomial,ite_eq_right (by have him := Finset.mem_range.mp hi;omega : m-i≠j)]
  · intro hNot
    exact (hNot (Finset.mem_range.mpr (by omega))).elim

theorem weightedReverse_degree (m : ℕ) (p : ℂ[X]) :
    (weightedReverse m p).degree < ((m+1:ℕ):WithBot ℕ) := by
  classical
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  simp only [weightedReverse,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_monomial,ite_eq_right (by omega : m-i≠j)]

theorem exponentialPrefix_degree (m : ℕ) (c : ℂ) :
    (exponentialPrefix m c).degree < ((m+1:ℕ):WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [exponentialPrefix_coeff,ite_eq_right (by omega)]

theorem weighted_convolution_coeff (m j : ℕ) (p : ℂ[X]) (c : ℂ) (hj : j ≤ m) :
    (weightedReverse m p*exponentialPrefix m c).coeff (m-j)=
      ∑ i ∈ Finset.range (m+1), if j ≤ i then
        p.coeff i*factorialScalar i*exponentialCoeff c (i-j) else 0 := by
  classical
  rw [weightedReverse,Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := by have h := Finset.mem_range.mp hi;omega
  rw [←C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases hji : j ≤ i
  · rw [ite_eq_left (by omega : m-i ≤ m-j),ite_eq_left hji,
      show m-j-(m-i)=i-j by omega,exponentialPrefix_coeff,ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega : ¬m-i ≤ m-j),ite_eq_right hji,mul_zero]

theorem taylor_coeff_range (m j : ℕ) (p : ℂ[X]) (c : ℂ) (hDegree : p.natDegree ≤ m) :
    (taylor c p).coeff j=∑ i ∈ Finset.range (m+1), if j ≤ i then
      p.coeff i*factorialScalar i*c^(i-j)/(factorialScalar (i-j)*factorialScalar j) else 0 := by
  classical
  rw [taylor_coeff_factorial_sum]
  apply Finset.sum_subset
  · intro i hi
    apply Finset.mem_range.mpr
    have h := le_natDegree_of_ne_zero ((mem_support_iff).mp hi)
    omega
  · intro i hi hNot
    have hZero : p.coeff i=0 := by
      by_contra hn
      exact hNot (mem_support_iff.mpr hn)
    simp only [hZero,zero_mul,zero_div,ite_self]

theorem taylor_from_convolution (m j : ℕ) (p : ℂ[X]) (c : ℂ)
    (hDegree : p.natDegree ≤ m) (hj : j ≤ m) :
    (weightedReverse m p*exponentialPrefix m c).coeff (m-j)/factorialScalar j=(taylor c p).coeff j := by
  classical
  rw [weighted_convolution_coeff m j p c hj,Finset.sum_div,taylor_coeff_range m j p c hDegree]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji,ite_eq_left hji,exponentialCoeff]
    ring
  · rw [ite_eq_right hji,ite_eq_right hji,zero_div]

theorem taylor_product_roots {m : ℕ} (roots : Fin m → ℂ) (c : ℂ) :
    taylor c (∏ i, (X-C (roots i)))=∏ i, (X-C (roots i-c)) := by
  rw [taylor_apply,Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp,map_sub]
  ring

theorem shifted_roots_cap {m : ℕ} (roots : Fin m → ℂ) (c : ℂ)
    (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hCenter : ‖c‖ ≤ 16) : ∀ i, ‖roots i-c‖ ≤ 17 := by
  intro i
  exact (norm_sub_le _ _).trans (by linarith [hRoots i])

end NLATaylorConvolutionAlgebra
end
