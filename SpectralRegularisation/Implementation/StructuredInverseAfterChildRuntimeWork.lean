module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildRootWork
public import SpectralRegularisation.Implementation.StructuredInverseSchurRuntimeWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildRuntime
open NLAStructuredInverseAfterChildProgram NLAUniformThinProductRuntime

theorem afterChildClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ d : Data, d.w ≤ 16*max 1 d.n →
      (afterChildClock q R d:ℝ) ≤ C*sizeWeight d.n d.w ω := by
  obtain ⟨ω,hTwo,hP,C,hC,hSchur⟩ :=
    NLAStructuredInverseSchurRuntime.schurClock_strict_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hP,C+2048,by positivity,?_⟩
  intro d hWidth
  have hS := hSchur (syntheticData d) hWidth
  change (NLAStructuredInverseSchurProgram.schurClock q R (syntheticData d):ℝ) ≤ C*sizeWeight d.n d.w ω at hS
  have hV : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ) := by exact_mod_cast le_max_left 1 d.n
  have hV2 : (1:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)^2 := by nlinarith
  have hNSquare : (d.n:ℝ)^2 ≤ ((max 1 d.n:ℕ):ℝ)^2 := by
    have h := Nat.mul_self_le_mul_self (le_max_right 1 d.n)
    simpa only [pow_two] using (by exact_mod_cast h :
      (d.n:ℝ)*(d.n:ℝ) ≤ ((max 1 d.n:ℕ):ℝ)*((max 1 d.n:ℕ):ℝ))
  have hPower := Real.one_le_rpow
    (by exact_mod_cast le_max_left 1 d.w : (1:ℝ) ≤ ((max 1 d.w:ℕ):ℝ)) (by linarith : 0 ≤ ω-2)
  have hArea : ((max 1 d.n:ℕ):ℝ)^2 ≤ sizeWeight d.n d.w ω := by
    dsimp only [sizeWeight]
    nlinarith only [mul_le_mul_of_nonneg_left hPower (sq_nonneg ((max 1 d.n:ℕ):ℝ))]
  dsimp only [afterChildClock,NLAStructuredInverseBlockJoinProgram.joinClock]
  have hLength : allocationArguments.length = 22 := rfl
  rw [hLength]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  nlinarith only [hS,hV2,hNSquare,hArea]

end NLAStructuredInverseAfterChildRuntime
