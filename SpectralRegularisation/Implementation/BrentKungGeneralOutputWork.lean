module

public import SpectralRegularisation.Implementation.BrentKungGeneralExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralOutput
open Polynomial NLABrentKungGeneralExecution NLABrentKungTraceFunctional

theorem outputCount_positive (W f v : Polynomial ℂ) (e : ℕ) : 0<outputCount W f v e := by
  classical
  unfold outputCount
  split_ifs <;> omega

theorem outputCount_le (W f v : Polynomial ℂ) (e dw : ℕ) (he : e ≤ dw) :
    outputCount W f v e ≤ dw+1 := by
  classical
  unfold outputCount
  split_ifs <;> omega

theorem outputPolynomial_degree {e : ℕ} (W f v : Polynomial ℂ) (roots : Fin e → ℂ) :
    (outputPolynomial W f v roots).degree<(outputCount W f v e : WithBot ℕ) := by
  classical
  unfold outputPolynomial outputCount
  split_ifs
  · simp
  · have hMonic:=rootPolynomial_monic (fun j=>f.eval (roots j)/v.eval (roots j))
    rw [degree_eq_natDegree hMonic.ne_zero,rootPolynomial_natDegree]
    exact_mod_cast Nat.lt_succ_self e

theorem outputPolynomial_zero_iff {e : ℕ} (W f v : Polynomial ℂ) (roots : Fin e → ℂ) :
    outputPolynomial W f v roots=0 ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z := by
  classical
  unfold outputPolynomial
  split_ifs with h
  · simp only [h,iff_true]
  · have hNonzero:=(rootPolynomial_monic (fun j=>f.eval (roots j)/v.eval (roots j))).ne_zero
    simp only [hNonzero,h,iff_false,not_false_eq_true]

end NLABrentKungGeneralOutput
end
