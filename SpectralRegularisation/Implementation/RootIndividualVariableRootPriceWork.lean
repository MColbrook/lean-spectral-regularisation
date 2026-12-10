module

public import SpectralRegularisation.Implementation.RootIndividualRootLogPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

/-- Include the root solver's actual positive-degree recurrence weight.
The coefficient is the fixed coefficient from its independently checked
runtime theorem; it does not depend on this input. -/
theorem retained_variable_root_price {n L front : ℕ} (F : ℕ) (C : ℝ) (hC : 0≤C)
    (hL : 1≤L) (cap : front≤F*(n+1)^2*L^8) :
    C*NLARootRecursionPositiveMass.weight n*
      (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)^12≤
      (C*retainedRootLogConstant F^12)*((n:ℝ)+1)^2*(L:ℝ)^11 := by
  have nbound : (max 1 n:ℕ)≤n+1:=by omega
  have weight : NLARootRecursionPositiveMass.weight n≤((n:ℝ)+1)^((19:ℝ)/10):=by
    unfold NLARootRecursionPositiveMass.weight
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact_mod_cast nbound
  have price:=retained_root_log_price F hL cap
  have first:=mul_le_mul_of_nonneg_right weight
    (show (0:ℝ)≤(NLARootRecursionLogSize.inputLog n
      (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)^12 by positivity)
  calc
    _=C*(NLARootRecursionPositiveMass.weight n*
        (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
          (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)^12):=by ring
    _≤C*(retainedRootLogConstant F^12*((n:ℝ)+1)^2*(L:ℝ)^11):=
      mul_le_mul_of_nonneg_left (first.trans price) hC
    _=_:=by ring

end NLARootIndividualReference
end
