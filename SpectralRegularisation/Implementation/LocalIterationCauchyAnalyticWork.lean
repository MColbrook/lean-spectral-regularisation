module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.LocalIterationCauchyDerivativeAlgebraWork

@[expose] public section

/-! The exact negative reciprocal-square sum is the genuine complex
derivative of the scalar Cauchy sum. Mathlib's field-quotient and finite
sum differentiation rules are reused; repeated poles are permitted. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyAnalytic
open NLAScalarCauchyNumeratorAlgebra NLALocalIterationCauchyDerivativeAlgebra

theorem cauchySum_hasDerivAt (m : ℕ) (points a b : ℕ → ℂ) (z : ℂ)
    (hAway : ∀ i<m,z≠points i) :
    HasDerivAt (cauchySum m points a b) (derivativeSum m points a b z) z := by
  have hTerm (i : ℕ) (hi : i ∈ Finset.range m) :
      HasDerivAt (fun w : ℂ=>a i*b i/(w-points i))
        (-(a i*b i/(z-points i)^2)) z := by
    have h:=(hasDerivAt_const z (a i*b i)).div
      ((hasDerivAt_id z).sub_const (points i))
      (sub_ne_zero.mpr (hAway i (Finset.mem_range.mp hi)))
    convert! h using 1; simp only [zero_mul,mul_one,zero_sub,neg_div,id_eq]
  convert! HasDerivAt.fun_sum hTerm using 1;
    simp only [derivativeSum,Finset.sum_neg_distrib]

end NLALocalIterationCauchyAnalytic
end
