module

public import SpectralRegularisation

@[expose] public section

/-! Finite coefficient ℓ1 bounds for recovery perturbation. No analytic
exponential or infinite convergence theorem is used. Pure mathematics only. -/
noncomputable section
set_option autoImplicit false
namespace NLAPolynomialCoefficientL1
open Polynomial
open scoped BigOperators

def absPolynomial (p : ℂ[X]) : ℝ[X] := p.sum fun n a=>monomial n ‖a‖
def coeffNorm (p : ℂ[X]) : ℝ := p.sum fun _ a=>‖a‖

theorem absPolynomial_coeff (p : ℂ[X]) (n : ℕ) : (absPolynomial p).coeff n=‖p.coeff n‖ := by
  classical
  by_cases hn : n∈p.support
  · simp [absPolynomial,Polynomial.sum_def,coeff_monomial,hn,eq_comm]
  · have hz : p.coeff n=0 := by simpa [Polynomial.mem_support_iff] using hn
    simp [absPolynomial,Polynomial.sum_def,coeff_monomial,hn,hz,eq_comm]

theorem absPolynomial_eval_one (p : ℂ[X]) : (absPolynomial p).eval 1=coeffNorm p := by
  simp only [absPolynomial,coeffNorm,Polynomial.sum_def,Polynomial.eval_finsetSum,eval_monomial,one_pow,mul_one]

theorem eval_one_mono (p q : ℝ[X]) (h : ∀ n,p.coeff n≤q.coeff n) : p.eval 1≤q.eval 1 := by
  classical
  let s:=p.support∪q.support
  have hp:=Polynomial.sum_eq_of_subset (p:=p) (fun _ (a : ℝ)=>a) (by intro i;rfl)
    (show p.support⊆s from Finset.subset_union_left)
  have hq:=Polynomial.sum_eq_of_subset (p:=q) (fun _ (a : ℝ)=>a) (by intro i;rfl)
    (show q.support⊆s from Finset.subset_union_right)
  simp only [eval_eq_sum,one_pow,mul_one,hp,hq]
  exact Finset.sum_le_sum fun n _=>h n

theorem coeffNorm_nonneg (p : ℂ[X]) : 0≤coeffNorm p := by
  classical
  exact Finset.sum_nonneg fun i _=>norm_nonneg (p.coeff i)

theorem coeffNorm_zero : coeffNorm (0:ℂ[X])=0 := by simp [coeffNorm,Polynomial.sum_def]

theorem coeffNorm_C (a : ℂ) : coeffNorm (C a)=‖a‖ := by
  classical
  by_cases ha : a=0
  · simp [ha,coeffNorm_zero]
  · simp [coeffNorm,Polynomial.sum_def,ha]

theorem coeffNorm_one : coeffNorm (1:ℂ[X])=1 := by simpa using coeffNorm_C 1

theorem coeffNorm_X : coeffNorm (X:ℂ[X])=1 := by simp [coeffNorm,Polynomial.sum_def]

theorem coeffNorm_add_le (p q : ℂ[X]) : coeffNorm (p+q)≤coeffNorm p+coeffNorm q := by
  have h:=eval_one_mono (absPolynomial (p+q)) (absPolynomial p+absPolynomial q) (fun n=>by
    simpa only [absPolynomial_coeff,coeff_add] using norm_add_le (p.coeff n) (q.coeff n))
  simpa only [absPolynomial_eval_one,eval_add] using h

theorem coeffNorm_mul_le (p q : ℂ[X]) : coeffNorm (p*q)≤coeffNorm p*coeffNorm q := by
  have h:=eval_one_mono (absPolynomial (p*q)) (absPolynomial p*absPolynomial q) (fun n=>by
    rw [absPolynomial_coeff,coeff_mul,coeff_mul]
    simpa only [absPolynomial_coeff,norm_mul] using
      norm_sum_le (Finset.HasAntidiagonal.antidiagonal n) (fun (x : ℕ×ℕ)=>p.coeff x.1*q.coeff x.2))
  simpa only [absPolynomial_eval_one,eval_mul] using h

theorem coeffNorm_neg (p : ℂ[X]) : coeffNorm (-p)=coeffNorm p := by
  have h : absPolynomial (-p)=absPolynomial p := by ext n;simp [absPolynomial_coeff]
  simpa only [absPolynomial_eval_one] using congrArg (fun q : ℝ[X]=>q.eval 1) h

theorem coeffNorm_sub_le (p q : ℂ[X]) : coeffNorm (p-q)≤coeffNorm p+coeffNorm q := by
  simpa only [sub_eq_add_neg,coeffNorm_neg] using coeffNorm_add_le p (-q)

theorem coeffNorm_C_mul (a : ℂ) (p : ℂ[X]) : coeffNorm (C a*p)=‖a‖*coeffNorm p := by
  have h : absPolynomial (C a*p)=C ‖a‖*absPolynomial p := by
    ext n
    rw [absPolynomial_coeff,coeff_C_mul,coeff_C_mul,absPolynomial_coeff,norm_mul]
  simpa only [absPolynomial_eval_one,eval_mul,eval_C] using congrArg (fun q : ℝ[X]=>q.eval 1) h

theorem coeffNorm_pow_le (p : ℂ[X]) (n : ℕ) : coeffNorm (p^n)≤coeffNorm p^n := by
  induction n with
  | zero => simp [coeffNorm_one]
  | succ n ih =>
    calc
      coeffNorm (p^(n+1))≤coeffNorm (p^n)*coeffNorm p := by
        simpa only [pow_succ] using coeffNorm_mul_le (p^n) p
      _≤coeffNorm p^n*coeffNorm p := mul_le_mul_of_nonneg_right ih (coeffNorm_nonneg p)
      _=coeffNorm p^(n+1) := (pow_succ _ _).symm

theorem coeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι→ℂ[X]) :
    coeffNorm (∑ i∈s,f i)≤∑ i∈s,coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (coeffNorm_add_le _ _).trans (add_le_add (le_refl (coeffNorm (f a))) ih)

theorem coeffNorm_prod_le {ι : Type*} (s : Finset ι) (f : ι→ℂ[X]) :
    coeffNorm (∏ i∈s,f i)≤∏ i∈s,coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_one]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (coeffNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffNorm_nonneg _))

theorem coefficient_norm_le (p : ℂ[X]) (n : ℕ) : ‖p.coeff n‖≤coeffNorm p := by
  classical
  by_cases hn : n∈p.support
  · exact Finset.single_le_sum (fun i _=>norm_nonneg (p.coeff i)) hn
  · have hz : p.coeff n=0 := by simpa [Polynomial.mem_support_iff] using hn
    simpa only [hz,norm_zero] using coeffNorm_nonneg p

theorem coeffNorm_le_of_coeff_le (p q : ℂ[X]) (h : ∀ n,‖p.coeff n‖≤‖q.coeff n‖) :
    coeffNorm p≤coeffNorm q := by
  have h':=eval_one_mono (absPolynomial p) (absPolynomial q) (fun n=>by
    simpa only [absPolynomial_coeff] using h n)
  simpa only [absPolynomial_eval_one] using h'

theorem rootProduct_bound {m : ℕ} (roots : Fin m→ℂ) (h : ∀ i,‖roots i‖≤1) :
    coeffNorm (∏ i,(X-C (roots i)))≤2^m := by
  have h1 : ∀ i,coeffNorm (X-C (roots i))≤2 := by
    intro i
    have hb:=coeffNorm_sub_le X (C (roots i))
    rw [coeffNorm_X,coeffNorm_C] at hb
    linarith [h i]
  apply (coeffNorm_prod_le Finset.univ _).trans
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>coeffNorm_nonneg _) (fun i _=>h1 i)

theorem reversedRootProduct_bound {m : ℕ} (roots : Fin m→ℂ) (h : ∀ i,‖roots i‖≤1) :
    coeffNorm (∏ i,(1-C (roots i)*X))≤2^m := by
  have h1 : ∀ i,coeffNorm (1-C (roots i)*X)≤2 := by
    intro i
    have hb:=coeffNorm_sub_le 1 (C (roots i)*X)
    rw [coeffNorm_one,coeffNorm_C_mul,coeffNorm_X,mul_one] at hb
    linarith [h i]
  apply (coeffNorm_prod_le Finset.univ _).trans
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>coeffNorm_nonneg _) (fun i _=>h1 i)

theorem finite_geometric_le_two (r : ℝ) (hr : 0≤r) (hrHalf : r≤1/2) (n : ℕ) :
    ∑ j∈Finset.range n,r^j≤2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,pow_succ,←Finset.sum_mul]
    have hm:=mul_le_mul_of_nonneg_right ih hr
    nlinarith [hm]

theorem finite_geometric_tail (r : ℝ) (hr : 0≤r) (hrHalf : r≤1/2) (n : ℕ) :
    ∑ j∈Finset.range n,r^(j+1)≤2*r := by
  simp only [pow_succ,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (finite_geometric_le_two r hr hrHalf n) hr

end NLAPolynomialCoefficientL1
end
