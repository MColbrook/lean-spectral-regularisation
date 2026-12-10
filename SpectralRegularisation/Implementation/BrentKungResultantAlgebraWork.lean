module

public import SpectralRegularisation.Implementation.BrentKungGeneralExecutionWork
public import SpectralRegularisation.Implementation.RationalResultantProductWork

@[expose] public section

noncomputable section
namespace NLABrentKungResultantAlgebra
open Polynomial NLABrentKungRawSaturationAlgebra NLABrentKungRawPowerGeometry
  NLABrentKungGeneralExecution NLABrentKungTraceFunctional

theorem normalized_recovery (W : Polynomial ℂ) (hW : W ≠ 0) :
    W=C W.leadingCoeff*normalizedModulus W := by
  have hSupport : W.degree<((W.natDegree+1 : ℕ) : WithBot ℕ) :=
    (natDegree_lt_iff_degree_lt hW).mp (Nat.lt_succ_self _)
  exact (NLAComplexPolynomialScale.scaledPolynomial_recovery W W.leadingCoeff (W.natDegree+1)
    hSupport (Or.inr (leadingCoeff_ne_zero.mpr hW))).symm

theorem removed_root (W v : Polynomial ℂ) (hW : W ≠ 0) (z : ℂ)
    (hz : (computedDivisor W v).IsRoot z) : v.IsRoot z := by
  rw [computedDivisor_eq W v hW] at hz
  exact ((NLABrentKungSaturation.saturationDivisor_isRoot_iff (normalizedModulus W) v z).mp hz).2

/-- The scalar is proved nonzero and fixed for all parameters. It is a
mathematical postcondition of the original inputs, never a runtime oracle.
The parameter resultant uses one fixed nominal second degree n throughout. -/
theorem output_resultant_scale {e : ℕ} (W f v : Polynomial ℂ) (hW : W ≠ 0) (roots : Fin e → ℂ)
    (hRoots : computedModulus W v=rootPolynomial roots) (n : ℕ)
    (hf : f.natDegree ≤ n) (hv : v.natDegree ≤ n) :
    ∃ cScale : ℂ,cScale ≠ 0 ∧ ∀ t : ℂ,
      W.resultant (f-C t*v) W.natDegree n=cScale*(outputPolynomial W f v roots).eval t := by
  classical
  by_cases hCommon : ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z
  · have hExists:=hCommon
    obtain ⟨z,hRoot,hF,hV⟩:=hExists
    refine ⟨1,one_ne_zero,?_⟩
    intro t
    rw [NLARationalResultantProduct.common_root_resultant_zero W f v hW z hRoot hF hV n hf hv t]
    simp only [outputPolynomial,if_pos hCommon,eval_zero,mul_zero]
  · obtain ⟨c,hc,hEq⟩:=NLARationalResultantProduct.exists_nonzero_scale_nonmonic_fin roots W
      (normalizedModulus W) (computedDivisor W v) (computedModulus W v) f v hW
      (normalized_recovery W hW) (computedDivisor_monic W v hW) (computedModulus_monic W v hW)
      (computed_factorization W v hW).symm (removed_root W v hW) (computedModulus_coprime W v hW)
      hCommon (by simpa only [rootPolynomial] using hRoots) n hf hv
    refine ⟨c,hc,?_⟩
    intro t
    simpa only [outputPolynomial,if_neg hCommon,rootPolynomial] using hEq t

end NLABrentKungResultantAlgebra
end
