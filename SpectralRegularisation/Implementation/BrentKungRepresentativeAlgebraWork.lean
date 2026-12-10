module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicFactorizationWork
public import SpectralRegularisation.Implementation.BrentKungModularInverseWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeAlgebra
open Polynomial NLABrentKungTraceFunctional NLABrentKungTraceExponentialAlgebra
variable {K : Type*} [Field K]

/-- A genuine Bezout divisibility relation suffices for each root occurrence.
The coefficient polynomial need not equal a particular choice-based inverse. -/
theorem inverse_eval (M v inverse : K[X]) (hInverse : M ∣ v*inverse-1)
 (z : K) (hz : M.IsRoot z) : v.eval z*inverse.eval z=1 := by
 obtain ⟨q,hq⟩ := hInverse
 have hEval := congrArg (Polynomial.eval z) hq
 have hZero : M.eval z=0 := hz
 simp only [eval_sub,eval_mul,eval_one,hZero,zero_mul] at hEval
 exact sub_eq_zero.mp hEval

theorem denominator_nonzero (M v inverse : K[X]) (hInverse : M ∣ v*inverse-1)
 (z : K) (hz : M.IsRoot z) : v.eval z≠0 := by
 intro hZero
 have h := inverse_eval M v inverse hInverse z hz
 rw [hZero,zero_mul] at h
 exact zero_ne_one h

theorem remainder_eval (M p : K[X]) (z : K) (hz : M.IsRoot z) :
 (p%M).eval z=p.eval z := by
 rw [EuclideanDomain.mod_eq_sub_mul_div]
 have hZero : M.eval z=0 := hz
 simp only [eval_sub,eval_mul,hZero,zero_mul,sub_zero]

theorem representative_eval (M f v inverse : K[X]) (hInverse : M ∣ v*inverse-1)
 (z : K) (hz : M.IsRoot z) : ((f*inverse)%M).eval z=f.eval z/v.eval z := by
 rw [remainder_eval M (f*inverse) z hz,eval_mul]
 apply (eq_div_iff (denominator_nonzero M v inverse hInverse z hz)).mpr
 calc
  (f.eval z*inverse.eval z)*v.eval z=f.eval z*(v.eval z*inverse.eval z) := by ring
  _=f.eval z := by rw [inverse_eval M v inverse hInverse z hz,mul_one]

theorem rootPolynomial_isRoot {n : ℕ} (roots : Fin n → K) (i : Fin n) :
 (rootPolynomial roots).IsRoot (roots i) := by
 rw [←factor_cofactor roots i]
 simp [Polynomial.IsRoot]

/-- Repetitions and zero rational values remain in the full padded product.
This algebraic bridge consumes a proved Bezout relation; it does not construct
or execute an inverse. -/
theorem characteristic_rational_values {n : ℕ} (roots : Fin n → ℂ)
 (M f v inverse : ℂ[X]) (hM : M=rootPolynomial roots) (hInverse : M ∣ v*inverse-1) :
 characteristicFromTraces n M ((f*inverse)%M)=
   rootPolynomial (fun i => f.eval (roots i)/v.eval (roots i)) := by
 rw [hM,characteristicFromTraces_factorization]
 congr 1
 funext i
 exact representative_eval (rootPolynomial roots) f v inverse (by simpa only [←hM] using hInverse)
   (roots i) (rootPolynomial_isRoot roots i)

end NLABrentKungRepresentativeAlgebra
