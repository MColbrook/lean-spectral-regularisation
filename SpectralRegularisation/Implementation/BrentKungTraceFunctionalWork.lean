module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

/-! The derivative/remainder trace functional retains repeated roots.
Every root occurrence contributes once, with no distinctness assumption or
division by a root difference. This is algebra, not an executed table. -/

noncomputable section
namespace NLABrentKungTraceFunctional
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

def rootPolynomial {n : ℕ} (roots : Fin n → K) : K[X] := ∏ i, (X-C (roots i))
def cofactor {n : ℕ} (roots : Fin n → K) (i : Fin n) : K[X] :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (X-C (roots j))
def traceFunctional (M p : K[X]) : K := ((derivative M*p)%M).coeff (M.natDegree-1)

theorem rootPolynomial_monic {n : ℕ} (roots : Fin n → K) : (rootPolynomial roots).Monic := by
  exact monic_prod_of_monic _ _ (by intro i hi;exact monic_X_sub_C _)

theorem rootPolynomial_natDegree {n : ℕ} (roots : Fin n → K) : (rootPolynomial roots).natDegree=n := by
  unfold rootPolynomial
  rw [natDegree_prod_of_monic _ _ (by intro i hi;exact monic_X_sub_C _)]
  simp

theorem cofactor_monic {n : ℕ} (roots : Fin n → K) (i : Fin n) : (cofactor roots i).Monic := by
  exact monic_prod_of_monic _ _ (by intro j hj;exact monic_X_sub_C _)

theorem cofactor_natDegree {n : ℕ} (roots : Fin n → K) (i : Fin n) :
    (cofactor roots i).natDegree=n-1 := by
  unfold cofactor
  rw [natDegree_prod_of_monic _ _ (by intro j hj;exact monic_X_sub_C _)]
  simp

theorem cofactor_top {n : ℕ} (roots : Fin n → K) (i : Fin n) :
    (cofactor roots i).coeff (n-1)=1 := by
  rw [←cofactor_natDegree roots i]
  exact (cofactor_monic roots i).coeff_natDegree

theorem factor_cofactor {n : ℕ} (roots : Fin n → K) (i : Fin n) :
    (X-C (roots i))*cofactor roots i=rootPolynomial roots := by
  simpa only [cofactor,rootPolynomial] using
    (Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun j => (X-C (roots j) : K[X])) (Finset.mem_univ i))

theorem derivative_rootPolynomial {n : ℕ} (roots : Fin n → K) :
    derivative (rootPolynomial roots)=∑ i,cofactor roots i := by
  unfold rootPolynomial cofactor
  rw [derivative_prod_finset]
  simp

theorem cofactor_degree_lt {n : ℕ} (roots : Fin n → K) (i : Fin n) :
    (cofactor roots i).degree < (rootPolynomial roots).degree := by
  rw [degree_eq_natDegree (cofactor_monic roots i).ne_zero,
    degree_eq_natDegree (rootPolynomial_monic roots).ne_zero,
    cofactor_natDegree,rootPolynomial_natDegree]
  have hi := i.isLt
  have hn : 0 < n := by omega
  exact_mod_cast (show n-1<n by omega)

theorem cofactor_remainder {n : ℕ} (roots : Fin n → K) (p : K[X]) (i : Fin n) :
    (p*cofactor roots i)%rootPolynomial roots=C (p.eval (roots i))*cofactor roots i := by
  have hLinear : X-C (roots i) ∣ p-C (p.eval (roots i)) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨q,hq⟩ := hLinear
  have hDiv : rootPolynomial roots ∣ p*cofactor roots i-C (p.eval (roots i))*cofactor roots i := by
    refine ⟨q,?_⟩
    rw [←sub_mul,hq,←factor_cofactor roots i]
    ring
  have hMod : (C (p.eval (roots i))*cofactor roots i)%rootPolynomial roots=
      C (p.eval (roots i))*cofactor roots i := by
    by_cases hZero : p.eval (roots i)=0
    · simp only [hZero,C_0,zero_mul,EuclideanDomain.zero_mod]
    · apply (mod_eq_self_iff (rootPolynomial_monic roots).ne_zero).mpr
      rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hZero)]
      exact cofactor_degree_lt roots i
  have hResult := EuclideanDomain.mod_eq_zero.mpr hDiv
  rw [Polynomial.sub_mod,hMod] at hResult
  exact sub_eq_zero.mp hResult

theorem sum_mod {ι : Type*} (s : Finset ι) (f : ι → K[X]) (M : K[X]) :
    (∑ i ∈ s,f i)%M=∑ i ∈ s,(f i)%M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,Polynomial.add_mod,ih]

theorem derivative_product_remainder {n : ℕ} (roots : Fin n → K) (p : K[X]) :
    (derivative (rootPolynomial roots)*p)%rootPolynomial roots=
      ∑ i,C (p.eval (roots i))*cofactor roots i := by
  rw [mul_comm,derivative_rootPolynomial,Finset.mul_sum,sum_mod]
  apply Finset.sum_congr rfl
  intro i hi
  exact cofactor_remainder roots p i

theorem traceFunctional_rootPolynomial {n : ℕ} (roots : Fin n → K) (p : K[X]) :
    traceFunctional (rootPolynomial roots) p=∑ i,p.eval (roots i) := by
  unfold traceFunctional
  rw [derivative_product_remainder,rootPolynomial_natDegree]
  simp only [finsetSum_coeff,coeff_C_mul,cofactor_top,mul_one]

end NLABrentKungTraceFunctional
