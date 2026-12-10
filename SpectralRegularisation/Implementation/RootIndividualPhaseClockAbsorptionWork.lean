module

public import SpectralRegularisation.Implementation.RootIndividualPhaseTransformChargeWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootIndividualReference
open NLARootLocalStagePotential NLARootFirstIndividualPhase NLAExternalUniformMatrixBackend

def variablePhaseConstant : ℝ :=
  NLAPhaseWeightRuntime.clockConstant 7 + NLAPhaseMultipointRuntime.clockConstant 7 + 13

/-- Charge the clock of the fixed computed discriminant/weighted-phase
program to explicit functions of the dimension and precision level. -/
theorem round_phase_clock (be : UniformBackend) (p : Parameters) {Ab A : ℕ}
    (amplitude : (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (ad : A≤2*Ab) : clock be p.n Ab A ≤ absorptionConstant be*rate p.n + variablePhaseConstant*transformCharge p := by
  obtain ⟨pad,circle⟩:=round_transform_sizes p.n Ab A ad
  have hp:=(round_transform_charge p amplitude pad.1 pad.2).1
  have hc:=(round_transform_charge p amplitude circle.1 circle.2).2
  have small := show 1+Ab≤commonSize (p.n+Ab) by unfold commonSize;omega
  have ha:=(round_transform_charge p amplitude (show 1≤1+Ab by omega) small).1
  have h1 : (1:ℝ)≤((1+Ab:ℕ):ℝ):=by exact_mod_cast (show 1≤1+Ab by omega)
  have he : (1:ℝ)≤NLAPolynomialClientRuntime.exponent 7:=by norm_num [NLAPolynomialClientRuntime.exponent]
  have linear : ((1+Ab:ℕ):ℝ)≤((1+Ab:ℕ):ℝ)^NLAPolynomialClientRuntime.exponent 7 :=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 he
  have hA:=linear.trans ha
  have hG:=mul_le_mul_of_nonneg_left (g_majorant_bound be p.n 1 1 p.order (by decide) (by decide))
    (NLABrentKungDiscriminantRuntime.clockConstant_positive be).le
  have hW:=mul_le_mul_of_nonneg_left hp (NLAPhaseWeightRuntime.clockConstant_positive 7).le
  have hC:=mul_le_mul_of_nonneg_left hc (NLAPhaseMultipointRuntime.clockConstant_positive 7).le
  have hM:=mul_le_mul_of_nonneg_left (evaluation_power_bound p.n 1 1 p.order (by decide) (by decide))
    (NLAPolynomialMultipointRuntime.clockConstant_positive 7).le
  have hO:=overhead_bound p.n 1 1 p.order (by decide) (by decide)
  have sr : 0≤sizeConstant*rate p.n:=mul_nonneg sizeConstant_positive.le (by linarith only [rate_one p.n])
  have w0:=mul_nonneg (NLAPhaseWeightRuntime.clockConstant_positive 7).le sr
  have c0:=mul_nonneg (NLAPhaseMultipointRuntime.clockConstant_positive 7).le sr
  push_cast at hA
  dsimp only [clock,NLADiscriminantPaddedPrefix.gClock,NLAFastComputedPhaseRuntime.costBound,
    NLAFastWeightedPhaseRuntime.costBound,absorptionConstant,variablePhaseConstant]
  norm_num only [Nat.cast_one] at hO
  nlinarith only [hG,hW,hC,hM,hO,hA,w0,c0]

end NLARootIndividualReference
end
