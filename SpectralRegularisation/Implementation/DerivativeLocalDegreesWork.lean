module

public import SpectralRegularisation.Implementation.DerivativeLocalQuotientWork
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

/-! AI exact degree bookkeeping for the local derivative argument. -/
noncomputable section
namespace NLADerivativeLocalDegrees
open scoped BigOperators
open NLADerivativeLocalQuotient

theorem iterate_derivative_natDegree (p : Polynomial ℂ) (hp : p≠0) (l d : ℕ)
    (hDegree : p.natDegree=l+d) : ((Polynomial.derivative)^[l] p).natDegree=d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · simpa only [hDegree,Nat.add_sub_cancel_left] using Polynomial.natDegree_iterate_derivative p l
  · rw [Polynomial.coeff_iterate_derivative,nsmul_eq_mul,Nat.add_comm d l]
    apply mul_ne_zero
    · exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_right l d)).ne'
    · rw [← hDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp

theorem selected_factor_quotient_degree (l d : ℕ) (hd : 0 < d)
    (p s : Polynomial ℂ) (hp : p≠0) (a : Fin (l+1) → ℂ)
    (hFactor : p=(∏ i, (Polynomial.X-Polynomial.C (a i)))*s)
    (hDegree : p.natDegree=l+d) : s.natDegree<d := by
  have hq := product_linear_monic Finset.univ a
  have hs : s≠0 := by
    intro hs
    apply hp
    simpa [hs] using hFactor
  have hmul := Polynomial.natDegree_mul hq.ne_zero hs
  have hqDeg : (∏ i, (Polynomial.X-Polynomial.C (a i))).natDegree=l+1 := by
    simp
  rw [← hFactor,hDegree,hqDeg] at hmul
  omega

end NLADerivativeLocalDegrees
end
