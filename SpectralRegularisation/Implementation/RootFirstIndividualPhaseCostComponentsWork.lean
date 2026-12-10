module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCostSizeWork

@[expose] public section

/-! Explicit common-size absorption of the true padded g and weighted
phase costs. All actual dyadic budgets are bounded by the first c0=0. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open NLAExternalUniformMatrixBackend

theorem actual_sizes (n Ab A : ℕ) (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    (1 ≤ NLABrentKungDiscriminantRuntime.rateSize n ∧ NLABrentKungDiscriminantRuntime.rateSize n ≤ commonSize n) ∧
    (1 ≤ NLAPhaseWeightLayout.padCount (2*n+1) A ∧ NLAPhaseWeightLayout.padCount (2*n+1) A ≤ commonSize n) ∧
    (1 ≤ NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A ∧ NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A ≤ commonSize n) ∧
    (1 ≤ n+1+n+2 ∧ n+1+n+2 ≤ commonSize n) ∧
    (1 ≤ 2*n+1 ∧ 2*n+1 ≤ commonSize n) := by
  have hA4 : A ≤ 4 := by omega
  have hCircle : NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A=401*(2*n+1+64*A)+6 := by
    simp only [NLAFastWeightedPhaseRuntime.circleSize,NLAPhaseWeightLayout.outputCount_eq,
      NLAPhaseMultipointProgram.sampleCount,NLAPhaseMultipointProgram.mesh]
    ring
  rw [hCircle]
  dsimp only [NLABrentKungDiscriminantRuntime.rateSize,NLAPhaseWeightLayout.padCount,
    NLAPhaseWeightLayout.taylorCount,commonSize]
  omega

theorem polynomial_exponent : NLAPolynomialClientRuntime.exponent 7 ≤ 2 := by
  norm_num [NLAPolynomialClientRuntime.exponent]

theorem g_majorant_bound (backend : UniformBackend) (n Ab A : ℕ)
    (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n) ≤ sizeConstant*rate n := by
  have hSize:=(actual_sizes n Ab A hn hAb hA).1
  have hGamma : NLABrentKungBlockRuntime.projectionExponent backend ≤ 2 := by
    have h:= (NLABrentKungBlockRuntime.projectionExponent_bounds backend).2
    linarith
  have hLog : (Nat.clog 2 (NLABrentKungDiscriminantRuntime.rateSize n):ℝ)+2 ≤
      (Nat.clog 2 (NLABrentKungDiscriminantRuntime.rateSize n):ℝ)+4 := by linarith
  have hCube:=pow_le_pow_left₀ (by positivity : (0:ℝ) ≤
    (Nat.clog 2 (NLABrentKungDiscriminantRuntime.rateSize n):ℝ)+2) hLog 3
  exact (mul_le_mul_of_nonneg_right hCube (Real.rpow_nonneg
    (Nat.cast_nonneg (NLABrentKungDiscriminantRuntime.rateSize n)) _)).trans
      (log_power_bound hSize.1 hSize.2 (by decide : 3 ≤ 4) _ hGamma)

theorem weight_power_bound (n Ab A : ℕ) (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    (NLAPhaseWeightLayout.padCount (2*n+1) A:ℝ)^NLAPolynomialClientRuntime.exponent 7 ≤ sizeConstant*rate n := by
  have hSize:=(actual_sizes n Ab A hn hAb hA).2.1
  simpa only [pow_zero,one_mul] using
    log_power_bound hSize.1 hSize.2 (by decide : 0 ≤ 4) _ polynomial_exponent

theorem circle_power_bound (n Ab A : ℕ) (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    ((Nat.clog 2 (NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A):ℝ)+4)^2*
      (NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A:ℝ)^NLAPolynomialClientRuntime.exponent 7 ≤ sizeConstant*rate n := by
  have hSize:=(actual_sizes n Ab A hn hAb hA).2.2.1
  exact log_power_bound hSize.1 hSize.2 (by decide : 2 ≤ 4) _ polynomial_exponent

theorem evaluation_power_bound (n Ab A : ℕ) (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    ((Nat.clog 2 (n+1+n+2):ℝ)+4)^2*(n+1+n+2:ℕ)^NLAPolynomialClientRuntime.exponent 7 ≤ sizeConstant*rate n := by
  have hSize:=(actual_sizes n Ab A hn hAb hA).2.2.2.1
  exact log_power_bound hSize.1 hSize.2 (by decide : 2 ≤ 4) _ polynomial_exponent

theorem common_linear_bound (n : ℕ) :
    (commonSize n:ℝ)*((Nat.clog 2 (commonSize n):ℝ)+4) ≤ sizeConstant*rate n := by
  have hu : 1 ≤ commonSize n := by unfold commonSize;omega
  simpa only [pow_one,Real.rpow_one,mul_comm] using
    log_power_bound hu le_rfl (by decide : 1 ≤ 4) 1 (by norm_num)

theorem overhead_bound (n Ab A : ℕ) (hn : 2 ≤ n) (hAb : Ab ≤ 2) (hA : A ≤ 2*Ab) :
    38*(n:ℝ)+63+13*(Ab:ℝ)+10+30*((2*n+1:ℕ):ℝ)+
      ((n*(11*Nat.clog 2 (2*n+1)+106)+8*(2*n):ℕ):ℝ)+157+89 ≤ 1000*sizeConstant*rate n := by
  have hSizes:=actual_sizes n Ab A hn hAb hA
  have hNatN : n ≤ commonSize n := by unfold commonSize;omega
  have hN : (n:ℝ) ≤ commonSize n := by exact_mod_cast hNatN
  have hK : ((2*n+1:ℕ):ℝ) ≤ commonSize n := by exact_mod_cast hSizes.2.2.2.2.2
  have hLog : (Nat.clog 2 (2*n+1):ℝ) ≤ Nat.clog 2 (commonSize n) := by
    exact_mod_cast Nat.clog_mono_right 2 hSizes.2.2.2.2.2
  have hAbR : (Ab:ℝ) ≤ 2 := by exact_mod_cast hAb
  have hProd : (n:ℝ)*(11*(Nat.clog 2 (2*n+1):ℝ)+160) ≤
      (commonSize n:ℝ)*(11*(Nat.clog 2 (commonSize n):ℝ)+160) :=
    mul_le_mul hN (by linarith) (by positivity) (by positivity)
  have hLinear:=common_linear_bound n
  have hConst : (1:ℝ) ≤ sizeConstant := by norm_num [sizeConstant]
  have hScale : (1:ℝ) ≤ sizeConstant*rate n := by
    simpa only [one_mul] using mul_le_mul hConst (rate_one n)
      (by norm_num : (0:ℝ) ≤ 1) (le_of_lt sizeConstant_positive)
  have hUL : 0 ≤ (commonSize n:ℝ)*(Nat.clog 2 (commonSize n):ℝ) := by positivity
  push_cast at hK ⊢
  nlinarith only [hProd,hLinear,hScale,hK,hAbR,hUL,Nat.cast_nonneg (commonSize n) (α:=ℝ)]

end NLARootFirstIndividualPhase
end
