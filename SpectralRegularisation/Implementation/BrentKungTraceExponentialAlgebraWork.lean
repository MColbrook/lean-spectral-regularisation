module

public import SpectralRegularisation.Implementation.FormalLogExpCongruenceWork
public import SpectralRegularisation.Implementation.BrentKungTraceFunctionalWork
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace NLABrentKungTraceExponentialAlgebra
open PowerSeries NLAFormalLogExp
open scoped BigOperators

def linearFactor (z : ℂ) : PowerSeries ℂ := 1+(-z) • X

theorem linearFactor_constant (z : ℂ) : constantCoeff (linearFactor z)=1 := by
  simp [linearFactor]

theorem log_linearFactor (z : ℂ) :
    logOf (linearFactor z)=PowerSeries.rescale (-z) (PowerSeries.log ℂ) := by
  rw [logOf_eq,linearFactor,add_sub_cancel_left,←rescale_eq_subst]

theorem coeff_log_linearFactor (z : ℂ) (n : ℕ) :
    coeff n (logOf (linearFactor z))=if n=0 then 0 else -(z^n)/(n:ℂ) := by
  rw [log_linearFactor,coeff_rescale,coeff_log]
  by_cases hn : n=0
  · simp [hn]
  · rw [ite_eq_right hn,ite_eq_right hn]
    simp only [map_div₀,map_pow,map_neg,map_one,map_natCast]
    rw [←mul_div_assoc]
    congr 1
    calc
      (-z)^n*((-1:ℂ)^(n+1))=((-z)^n*(-1:ℂ)^n)*(-1) := by rw [pow_succ];ring
      _=((-z)*(-1))^n*(-1) := by rw [mul_pow]
      _=-(z^n) := by simp

def factorProduct {n : ℕ} (values : Fin n → ℂ) : PowerSeries ℂ :=
  ∏ i,linearFactor (values i)

def traceSeries (M p : Polynomial ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => if i=0 then 0 else
    -(NLABrentKungTraceFunctional.traceFunctional M (p^i))/(i:ℂ)

theorem factorProduct_constant {n : ℕ} (values : Fin n → ℂ) :
    constantCoeff (factorProduct values)=1 := by
  simp [factorProduct,linearFactor_constant]

theorem logOf_factorProduct {n : ℕ} (values : Fin n → ℂ) :
    logOf (factorProduct values)=∑ i,logOf (linearFactor (values i)) := by
  classical
  have h (s : Finset (Fin n)) :
      logOf (∏ i ∈ s,linearFactor (values i))=∑ i ∈ s,logOf (linearFactor (values i)) := by
    induction s using Finset.induction_on with
    | empty => simp [logOf_eq]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        logOf_product _ _ (linearFactor_constant _) (by simp [linearFactor_constant]),ih]
  exact h Finset.univ

theorem traceSeries_eq_log_product {n : ℕ} (roots : Fin n → ℂ) (p : Polynomial ℂ) :
    traceSeries (NLABrentKungTraceFunctional.rootPolynomial roots) p=
      logOf (factorProduct (fun i => p.eval (roots i))) := by
  ext i
  rw [traceSeries,coeff_mk,logOf_factorProduct,map_sum]
  simp only [coeff_log_linearFactor]
  by_cases hi : i=0
  · simp [hi]
  · simp only [ite_eq_right hi,NLABrentKungTraceFunctional.traceFunctional_rootPolynomial,
      Polynomial.eval_pow,div_eq_mul_inv,Finset.sum_mul,Finset.sum_neg_distrib,neg_mul]

/-- Exact multiplicity-preserving characteristic-product identity, before any
finite truncation or execution. Each root occurrence contributes one factor. -/
theorem exp_traceSeries_rootPolynomial {n : ℕ} (roots : Fin n → ℂ) (p : Polynomial ℂ) :
    expOf (traceSeries (NLABrentKungTraceFunctional.rootPolynomial roots) p)=
      factorProduct (fun i => p.eval (roots i)) := by
  rw [traceSeries_eq_log_product,expOf_logOf _ (factorProduct_constant _)]

def reciprocalPolynomial {n : ℕ} (values : Fin n → ℂ) : Polynomial ℂ :=
  (NLABrentKungTraceFunctional.rootPolynomial values).reverse

theorem coe_reverse_linear (z : ℂ) :
    (((Polynomial.X-Polynomial.C z : Polynomial ℂ).reverse : Polynomial ℂ) : PowerSeries ℂ)=
      linearFactor z := by
  rw [Polynomial.reverse,Polynomial.natDegree_X_sub_C,Polynomial.reflect_sub,
    Polynomial.reflect_one_X,Polynomial.reflect_C]
  simp [linearFactor,PowerSeries.smul_eq_C_mul,sub_eq_add_neg]

theorem reciprocalPolynomial_coe {n : ℕ} (values : Fin n → ℂ) :
    (reciprocalPolynomial values : PowerSeries ℂ)=factorProduct values := by
  classical
  have h (s : Finset (Fin n)) :
      (((∏ i ∈ s,(Polynomial.X-Polynomial.C (values i) : Polynomial ℂ)).reverse : Polynomial ℂ) :
        PowerSeries ℂ)=∏ i ∈ s,linearFactor (values i) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty,Polynomial.C_1,Polynomial.coe_one] using
        congrArg (fun f : Polynomial ℂ => (f : PowerSeries ℂ)) (Polynomial.reverse_C (1:ℂ))
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,Polynomial.reverse_mul_of_domain]
      simp only [Polynomial.coe_mul,coe_reverse_linear,ih]
  exact h Finset.univ

theorem reciprocalPolynomial_natDegree {n : ℕ} (values : Fin n → ℂ) :
    (reciprocalPolynomial values).natDegree≤n := by
  exact (Polynomial.reverse_natDegree_le _).trans
    (NLABrentKungTraceFunctional.rootPolynomial_natDegree values).le

/-- Padded reflection uses n even when some values vanish and the reciprocal
polynomial has smaller degree. This retains zero factors in the monic product. -/
theorem reciprocalPolynomial_reflect {n : ℕ} (values : Fin n → ℂ) :
    Polynomial.reflect n (reciprocalPolynomial values)=
      NLABrentKungTraceFunctional.rootPolynomial values := by
  rw [reciprocalPolynomial,Polynomial.reverse,
    NLABrentKungTraceFunctional.rootPolynomial_natDegree,Polynomial.reflect_reflect]

theorem trunc_factorProduct {n : ℕ} (values : Fin n → ℂ) :
    PowerSeries.trunc (n+1) (factorProduct values)=reciprocalPolynomial values := by
  rw [←reciprocalPolynomial_coe]
  ext i
  rw [PowerSeries.coeff_trunc,Polynomial.coeff_coe]
  by_cases hi : i<n+1
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    have hni : n < i := by omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((reciprocalPolynomial_natDegree values).trans_lt hni)).symm

def tracePrefix (e : ℕ) (M p : Polynomial ℂ) : Polynomial ℂ :=
  PowerSeries.trunc (e+1) (traceSeries M p)

theorem tracePrefix_constant (e : ℕ) (M p : Polynomial ℂ) :
    (tracePrefix e M p).coeff 0=0 := by
  simp [tracePrefix,PowerSeries.coeff_trunc,traceSeries]

theorem finite_exp_tracePrefix {n : ℕ} (roots : Fin n → ℂ) (p : Polynomial ℂ) :
    PowerSeries.trunc (n+1) (expOf (tracePrefix n
      (NLABrentKungTraceFunctional.rootPolynomial roots) p : PowerSeries ℂ))=
      reciprocalPolynomial (fun i => p.eval (roots i)) := by
  let M := NLABrentKungTraceFunctional.rootPolynomial roots
  have hZero : constantCoeff (traceSeries M p)=0 := by simp [traceSeries]
  have hPrefixZero : constantCoeff (tracePrefix n M p : PowerSeries ℂ)=0 := by
    simpa only [Polynomial.constantCoeff_coe] using tracePrefix_constant n M p
  have hPrecision := NLAFormalLogExpCongruence.truncation_precision (n+1) (traceSeries M p)
  have hExp := NLAFormalLogExpCongruence.expOf_congruence (n+1) _ _ hZero hPrefixZero hPrecision
  have hTrunc := NLAFormalLogExpCongruence.trunc_eq_of_precision (n+1) _ _ hExp
  rw [exp_traceSeries_rootPolynomial, trunc_factorProduct] at hTrunc
  exact hTrunc.symm

def characteristicFromTraces (e : ℕ) (M p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.reflect e (PowerSeries.trunc (e+1)
    (expOf (tracePrefix e M p : PowerSeries ℂ)))

theorem characteristicFromTraces_factorization {n : ℕ} (roots : Fin n → ℂ) (p : Polynomial ℂ) :
    characteristicFromTraces n (NLABrentKungTraceFunctional.rootPolynomial roots) p=
      NLABrentKungTraceFunctional.rootPolynomial (fun i => p.eval (roots i)) := by
  rw [characteristicFromTraces,finite_exp_tracePrefix,reciprocalPolynomial_reflect]

end NLABrentKungTraceExponentialAlgebra
