module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsExecutionWork
public import SpectralRegularisation.Implementation.RootSeedPairRuntimeBridgeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem leftValues_from_core {s f : MachineState} (h : NLARootPairNormalisation.Core s f) :
    leftValues f.registers=NLARootSeedPairNormalization.left
      ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩ (f.registers 17) := by
  by_cases hr : f.registers 17=0
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [leftValues,NLARootSeedPairNormalization.left,NLARootSeedPairAlgebra.coefficient,
        h.normalised0,h.normalised1,h.normalised2,h.normalised3,hr]
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [leftValues,NLARootSeedPairNormalization.left,NLARootSeedPairAlgebra.coefficient,
        h.normalised0,h.normalised1,h.normalised2,h.normalised3,div_eq_mul_inv] <;>
      field_simp [hr] <;> ring

theorem rightValues_adjoint (r : ℕ → ℝ) :
    rightValues r=((r 14)^2/r 9) • (leftValues r).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rightValues,leftValues,Matrix.conjTranspose_apply,pow_two] <;> ring

theorem positive_measured {s f : MachineState} (h : Output s f) (hc : f.registers 4 ≠ 0) :
    0 < NLARootSeedPairAlgebra.energy ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩ ∧
    f.registers 9 ≠ 0 ∧ f.registers 17 ≠ 0 ∧ f.registers 14 ≠ 0 ∧
    NLARootSeedPairAlgebra.energy ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩=
      (f.registers 4)^2*f.registers 9 ∧
    f.registers 17=f.registers 4*f.registers 14 := by
  have hcn : NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)≠0 :=
    fun heq => hc (h.scale.trans heq)
  have hcp : 0 < NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    have hn : 0 ≤ NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
      unfold NLARootPairNormalisation.pairScale
      positivity
    by_contra hnot
    apply hcn
    linarith
  have hs:=NLAPairScaleArithmetic.grouped_spec (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) hcp
  have hq : 1 ≤ f.registers 9 := by rw [h.squareSum];exact hs.1
  have hE : NLARootSeedPairAlgebra.energy ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩=
      (f.registers 4)^2*f.registers 9 := by
    rw [h.scale,h.squareSum]
    simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two,NLARootPairNormalisation.pairScale,NLARootPairNormalisation.pairQ] using hs.2.2
  have hp : 0 < NLARootSeedPairAlgebra.energy ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩ := by
    rw [hE]
    exact mul_pos (sq_pos_of_ne_zero hc) (by linarith)
  have hr : f.registers 17=f.registers 4*f.registers 14 := by
    simp [h.radius,h.scale,h.upper,NLARootPairNormalisation.pairRadius,hcn]
  have hl : NLARootSeedPairAlgebra.energy ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩≤(f.registers 17)^2 := by
    simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two] using h.lowerEnergy
  have hn : f.registers 17 ≠ 0 := by intro hzero;rw [hzero] at hl;norm_num at hl;linarith
  refine ⟨hp,by linarith,hn,?_,hE,hr⟩
  intro hu
  apply hn
  rw [hr,hu,mul_zero]

theorem matrices_positive {s f : MachineState} (h : Output s f) (hc : f.registers 4 ≠ 0) :
    coefficients f.registers 60=NLARootSeedPairNormalization.left
      ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩ (f.registers 17) ∧
    coefficients f.registers 68=NLARootSeedPairNormalization.right
      ⟨s.registers 0,s.registers 1⟩ ⟨s.registers 2,s.registers 3⟩ (f.registers 17) := by
  obtain ⟨hEpos,hq,hr,hu,hE,hproduct⟩:=positive_measured h hc
  have hflag : f.registers 16 ≠ 0 := by rw [h.flag,if_neg hc];norm_num
  have hL:=leftValues_from_core h.toCore
  have hR:=NLARootSeedPairRuntimeBridge.runtime_right_formula
    (⟨s.registers 0,s.registers 1⟩ : ℂ) ⟨s.registers 2,s.registers 3⟩
    (f.registers 4) (f.registers 14) (f.registers 9) hc hu hq hE
  rw [←hproduct,←hL] at hR
  constructor
  · rw [h.left,if_neg hflag,hL]
  · rw [h.right,if_neg hflag,rightValues_adjoint]
    exact hR.symm

theorem matrices_quality {s f : MachineState} (h : Output s f) :
    coefficients f.registers 60*coefficients f.registers 68=1 ∧
    coefficients f.registers 68*coefficients f.registers 60=1 ∧
    ‖coefficients f.registers 60‖≤1 ∧
    ‖coefficients f.registers 68‖≤1+2*(1/2)^(s.indices 0) := by
  have heps : (0:ℝ)≤2*(1/2)^(s.indices 0) := by positivity
  by_cases hc : f.registers 4=0
  · have hflag : f.registers 16=0 := by rw [h.flag,if_pos hc]
    have hL : coefficients f.registers 60=1 := by rw [h.left,if_pos hflag]
    have hR : coefficients f.registers 68=1 := by rw [h.right,if_pos hflag]
    rw [hL,hR]
    refine ⟨by simp,by simp,by simp,?_⟩
    simpa only [norm_one] using (le_add_of_nonneg_right heps : (1:ℝ)≤1+2*(1/2)^(s.indices 0))
  · obtain ⟨hEpos,hq,hr,hu,hE,hproduct⟩:=positive_measured h hc
    obtain ⟨hL,hR⟩:=matrices_positive h hc
    rw [hL,hR]
    apply NLARootSeedPairNormalization.rational_pair_elimination_bounds _ _ _ _ hr hEpos heps
    · simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two] using h.lowerEnergy
    · simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two] using h.upperEnergy

end NLARootSeedPairCoefficients
end
