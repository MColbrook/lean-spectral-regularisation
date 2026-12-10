module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsMathWork
public import SpectralRegularisation.Implementation.RootSeedSparsePairWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation NLARootSeedSparsePair
open scoped Matrix.Norms.L2Operator

theorem embedded_matrices_quality {n : ℕ} {s f : MachineState} (h : Output s f)
    (p q : Fin n) (hpq : p ≠ q) :
    sparsePair p q (coefficients f.registers 60)*sparsePair p q (coefficients f.registers 68)=1 ∧
    sparsePair p q (coefficients f.registers 68)*sparsePair p q (coefficients f.registers 60)=1 ∧
    ‖sparsePair p q (coefficients f.registers 60)‖ ≤ 1 ∧
    ‖sparsePair p q (coefficients f.registers 68)‖ ≤ 1+2*(1/2)^(s.indices 0) := by
  letI : Nonempty (Fin n):=⟨p⟩
  have heps : (0:ℝ) ≤ 2*(1/2)^(s.indices 0) := by positivity
  by_cases hc : f.registers 4=0
  · have hflag : f.registers 16=0 := by rw [h.flag,if_pos hc]
    have hL : coefficients f.registers 60=1 := by rw [h.left,if_pos hflag]
    have hR : coefficients f.registers 68=1 := by rw [h.right,if_pos hflag]
    rw [hL,hR,sparsePair_one p q hpq]
    refine ⟨by simp,by simp,by simp,?_⟩
    simpa only [norm_one] using (le_add_of_nonneg_right heps : (1:ℝ) ≤ 1+2*(1/2)^(s.indices 0))
  · obtain ⟨hEpos,hq,hr,hu,hE,hproduct⟩:=positive_measured h hc
    obtain ⟨hL,hR⟩:=matrices_positive h hc
    rw [hL,hR]
    apply sparse_rational_elimination_bounds p q hpq _ _ _ _ hr hEpos heps
    · simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two] using h.lowerEnergy
    · simpa [NLARootSeedPairAlgebra.energy,Complex.normSq_apply,pow_two] using h.upperEnergy

end NLARootSeedPairCoefficients
end
