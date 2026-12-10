module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCostComponentsWork

@[expose] public section

/-! Actual discriminant and weighted phase cost,with no n-dependent
backend or supplied cost callback. The independent exponent bounds and
ordinary kernel-checked size/log inequalities supply the absorption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open NLAExternalUniformMatrixBackend

def absorptionConstant (backend : UniformBackend) : ℝ :=
  (NLABrentKungDiscriminantRuntime.clockConstant backend+
    NLAPhaseWeightRuntime.clockConstant 7+NLAPhaseMultipointRuntime.clockConstant 7+
    2*NLAPolynomialMultipointRuntime.clockConstant 7+1000)*sizeConstant

theorem absorptionConstant_positive (backend : UniformBackend) : 0 < absorptionConstant backend := by
  have hG:=NLABrentKungDiscriminantRuntime.clockConstant_positive backend
  have hW:=NLAPhaseWeightRuntime.clockConstant_positive 7
  have hC:=NLAPhaseMultipointRuntime.clockConstant_positive 7
  have hM:=NLAPolynomialMultipointRuntime.clockConstant_positive 7
  unfold absorptionConstant
  exact mul_pos (by linarith) sizeConstant_positive

theorem actual_clock_bound (backend : UniformBackend) (n Ab A : ℕ)
    (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    clock backend n Ab A ≤ absorptionConstant backend*rate n := by
  have hG:=mul_le_mul_of_nonneg_left (g_majorant_bound backend n Ab A hn hAb hA)
    (NLABrentKungDiscriminantRuntime.clockConstant_positive backend).le
  have hW:=mul_le_mul_of_nonneg_left (weight_power_bound n Ab A hn hAb hA)
    (NLAPhaseWeightRuntime.clockConstant_positive 7).le
  have hC:=mul_le_mul_of_nonneg_left (circle_power_bound n Ab A hn hAb hA)
    (NLAPhaseMultipointRuntime.clockConstant_positive 7).le
  have hM:=mul_le_mul_of_nonneg_left (evaluation_power_bound n Ab A hn hAb hA)
    (NLAPolynomialMultipointRuntime.clockConstant_positive 7).le
  have hO:=overhead_bound n Ab A hn hAb hA
  dsimp only [clock,NLADiscriminantPaddedPrefix.gClock,NLAFastComputedPhaseRuntime.costBound,
    NLAFastWeightedPhaseRuntime.costBound,absorptionConstant]
  nlinarith only [hG,hW,hC,hM,hO]

theorem clock_bound (backend : UniformBackend) : ∃ C : ℝ,0 < C ∧
    ∀ n Ab A : ℕ,2 ≤ n → 1 ≤ Ab → Ab ≤ 2 → A ≤ 2*Ab →
      clock backend n Ab A ≤ C*(n+1:ℝ)^2*((Nat.clog 2 (n+1):ℝ)+2)^4 := by
  refine ⟨absorptionConstant backend,absorptionConstant_positive backend,?_⟩
  intro n Ab A hn _hPositive hAb hA
  simpa only [rate,mul_assoc] using actual_clock_bound backend n Ab A hn hAb hA

end NLARootFirstIndividualPhase
end
