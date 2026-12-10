module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseCostComponentsWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential NLARootFirstIndividualPhase

/-- All variable transform lengths are bounded in terms of the two physical
budget words. The circle count is the actual sample count in the code. -/
theorem round_transform_sizes (n Ab A : ℕ) (a : A≤2*Ab) :
    (1≤NLAPhaseWeightLayout.padCount (2*n+1) A ∧
      NLAPhaseWeightLayout.padCount (2*n+1) A≤commonSize (n+Ab)) ∧
    (1≤NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A ∧
      NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A≤commonSize (n+Ab)) := by
  have hc : NLAFastWeightedPhaseRuntime.circleSize (2*n+1) A=401*(2*n+1+64*A)+6 := by
    simp only [NLAFastWeightedPhaseRuntime.circleSize,NLAPhaseWeightLayout.outputCount_eq,
      NLAPhaseMultipointProgram.sampleCount,NLAPhaseMultipointProgram.mesh]
    ring
  rw [hc]
  dsimp only [NLAPhaseWeightLayout.padCount,NLAPhaseWeightLayout.taylorCount,commonSize]
  omega

/-- An exponent of 8/7 on a transform of length O(n^(3/2)L) fits in a
quadratic dimension budget. All powers are ordinary real powers. -/
theorem round_transform_power {u : ℕ} {S N L : ℝ} (hu : 1≤u) (hS : 1≤S)
    (hN : 1≤N) (hL : 1≤L) (len : (u:ℝ)≤S*N^((3:ℝ)/2)*L) :
    (u:ℝ)^NLAPolynomialClientRuntime.exponent 7 ≤ S^2*N^2*L^2 := by
  have hu' : (1:ℝ)≤u:=by exact_mod_cast hu
  have e : NLAPolynomialClientRuntime.exponent 7 ≤ (4:ℝ)/3 := by
    norm_num [NLAPolynomialClientRuntime.exponent]
  have zS : 0≤S:=by linarith only [hS]
  have zN : 0≤N:=by linarith only [hN]
  have zL : 0≤L:=by linarith only [hL]
  have s : S^((4:ℝ)/3)≤S^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hS (by norm_num : (4:ℝ)/3≤2)
  have l : L^((4:ℝ)/3)≤L^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4:ℝ)/3≤2)
  calc
    (u:ℝ)^NLAPolynomialClientRuntime.exponent 7 ≤ (u:ℝ)^((4:ℝ)/3) :=
      Real.rpow_le_rpow_of_exponent_le hu' e
    _ ≤ (S*N^((3:ℝ)/2)*L)^((4:ℝ)/3) :=
      Real.rpow_le_rpow (by positivity) len (by norm_num)
    _ = S^((4:ℝ)/3)*N^2*L^((4:ℝ)/3) := by
      rw [Real.mul_rpow (mul_nonneg zS (Real.rpow_nonneg zN _)) zL,
        Real.mul_rpow zS (Real.rpow_nonneg zN _),←Real.rpow_mul zN]
      norm_num
    _ ≤ S^2*N^2*L^2 := mul_le_mul (mul_le_mul_of_nonneg_right s (sq_nonneg _)) l
      (Real.rpow_nonneg zL _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end NLARootIndividualReference
end
