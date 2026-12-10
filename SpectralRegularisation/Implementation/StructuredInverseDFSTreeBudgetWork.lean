module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLocalRuntimeWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSClockExecutionWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSTreeBudget
open NLAStructuredInverseDFSClock NLAUniformThinProductRuntime

theorem dyadic_weight_double (level w : ℕ) (ω : ℝ) :
    sizeWeight (2^(level+1)) w ω=4*sizeWeight (2^level) w ω := by
  have hN : 1 ≤ 2^level := Nat.one_le_pow _ _ (by decide)
  have hNext : 1 ≤ 2^(level+1) := Nat.one_le_pow _ _ (by decide)
  have hCast : ((2^(level+1):ℕ):ℝ)=2*((2^level:ℕ):ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  simp only [sizeWeight,Nat.max_eq_right hN,Nat.max_eq_right hNext]
  rw [hCast]
  ring

/-- Solve the actual two-child recurrence with the dense cutoff, rather than
charging a dense inverse at every internal node. The two local budgets are
discharged from the checked dense/thin backends in the final rate theorem. -/
theorem treeClock_real_bound (q R : ℕ) (ω CL CB : ℝ) (hCL : 0 ≤ CL) (hCB : 0 ≤ CB)
    (hLeaf : ∀ N w : ℕ, 1 ≤ N → 1 ≤ w → N ≤ 2*w →
      ((2+NLAStructuredInverseDFSLeaf.leafClock q R N:ℕ):ℝ) ≤ CL*sizeWeight N w ω)
    (hBody : ∀ n w : ℕ, 1 ≤ n → 1 ≤ w → w ≤ n →
      ((2+bodyClock q R n w 0:ℕ):ℝ) ≤ CB*sizeWeight n w ω) :
    ∀ level w : ℕ, 1 ≤ w → (treeClock q R level w:ℝ) ≤ (CL+CB)*sizeWeight (2^level) w ω := by
  intro level
  induction level with
  | zero =>
    intro w hw
    have hb := hLeaf 1 w (by decide) hw (by omega)
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by unfold sizeWeight;positivity))
  | succ level ih =>
    intro w hw
    by_cases hCut : 2*w<2^(level+1)
    · have hn : 1 ≤ 2^level := Nat.one_le_pow _ _ (by decide)
      have hwN : w ≤ 2^level := by rw [pow_succ] at hCut;omega
      have hI := ih w hw
      have hB := hBody (2^level) w hn hw hwN
      have hArea : 0 ≤ sizeWeight (2^level) w ω := by unfold sizeWeight;positivity
      have hLArea := mul_nonneg hCL hArea
      have hBArea := mul_nonneg hCB hArea
      rw [treeClock,if_pos hCut,dyadic_weight_double]
      push_cast at hB ⊢
      nlinarith only [hI,hB,hLArea,hBArea]
    · have hn : 1 ≤ 2^(level+1) := Nat.one_le_pow _ _ (by decide)
      rw [treeClock,if_neg hCut]
      exact (hLeaf _ w hn hw (by omega)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by unfold sizeWeight;positivity))

end NLAStructuredInverseDFSTreeBudget

