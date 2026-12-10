module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecision
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector

/-- Pointwise bound for the exact natural weight returned by the selector.
The score is the squared projector/gap ratio, and the radius is the stored
positive field input to that very selector. -/
theorem radius_score_from_weight (s : MachineState) (i : ℕ) (K : ℝ)
    (order : 2 ≤ s.indices 0) (valid : i < s.indices 0)
    (radius : 0 < s.registers 114000) (nonneg : 0 ≤ K) (score_eq : score s i = K^2) :
    s.registers 114000 * K ≤ (2:ℝ)^20 * (s.indices 0 : ℝ) * 2^(weight s i) := by
  let n : ℝ := s.indices 0
  let r : ℝ := s.registers 114000
  let w := weight s i
  have npos : 0 < n := by dsimp [n]; exact_mod_cast (show 0<s.indices 0 by omega)
  have rpos : 0 < r := radius
  have left : 0 ≤ r*K := mul_nonneg rpos.le nonneg
  change r*K ≤ (2:ℝ)^20*n*2^w
  by_cases activeWord : active s i
  · have bound := (NLAIndividualReferenceSelectorWeightMath.active_weight_spec s order i valid activeWord).2.2
    have power : (4:ℝ)^(w+1) = ((2:ℝ)^w)^2*4 := by
      rw [pow_succ,show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,Nat.mul_comm 2 w,pow_mul]
    change r^2 * score s i / ((2:ℝ)^32*n^2) < (4:ℝ)^(w+1) at bound
    rw [score_eq,power] at bound
    have squared := (div_lt_iff₀ (show (0:ℝ)<2^32*n^2 by positivity)).1 bound
    apply (sq_le_sq₀ left (by positivity)).1
    calc
      (r*K)^2 ≤ ((2:ℝ)^w)^2*4*((2:ℝ)^32*n^2) := by simpa [mul_pow] using squared.le
      _ ≤ ((2:ℝ)^20*n*2^w)^2 := by
        have nn : 0 ≤ n^2*((2:ℝ)^w)^2 := by positivity
        norm_num at * <;> nlinarith only [nn]
  · have bounded : r^2*K^2 ≤ (2:ℝ)^40*n^2 := by
      have h := le_of_not_gt activeWord
      simpa only [active,score_eq,n,r] using h
    have zero := NLAIndividualReferenceSelectorWeightMath.inactive_weight s i activeWord
    change w=0 at zero
    rw [zero,pow_zero,mul_one]
    apply (sq_le_sq₀ left (by positivity)).1
    simpa only [mul_pow,←pow_mul] using bounded

end NLARootBatch.ReferencePrecision
end
