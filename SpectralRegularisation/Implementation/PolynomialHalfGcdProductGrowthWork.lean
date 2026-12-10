module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockRateWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork

@[expose] public section

/-! Uniform growth of the proof-only finite product-clock maximum, using
the public checked concrete Toom runtime bound. No peer proof body is read.
The Q=0 entry is handled separately; positive-size power bounds do not apply
to it by implication. All constants depend only on the fixed Toom parameter. -/

noncomputable section
namespace NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialHalfGcdClockBounds NLAPolynomialHalfGcdClockRate

def exponent (M : ℕ) : ℝ := 1+(M:ℝ)⁻¹

def productBase (M : ℕ) : ℝ :=
  ((NLAToomProductBackend.rootConstant (2^M)*(2^M)^2:ℕ):ℝ)+
    (NLAToomProductBackend.rootConstant (2^M):ℝ)+1

def productConstant (M : ℕ) : ℝ := productBase M*(5:ℝ)^exponent M

theorem exponent_ge_one (M : ℕ) : 1 ≤ exponent M := by
  have h : (0:ℝ) ≤ (M:ℝ)⁻¹ := by positivity
  unfold exponent
  linarith

theorem productBase_positive (M : ℕ) : 0 < productBase M := by unfold productBase;positivity

theorem productConstant_positive (M : ℕ) : 0 < productConstant M :=
  mul_pos (productBase_positive M) (Real.rpow_pos_of_pos (by norm_num) _)

theorem rootClock_bound_all (M Q : ℕ) (hM : 0 < M) :
    (NLAToomRootExecution.rootClock (2^M) Q:ℝ) ≤ productBase M*(max 1 Q:ℕ)^exponent M := by
  by_cases hz : Q=0
  · subst Q
    have hk : 2 ≤ 2^M := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
    have h := NLAToomProductBackend.rootClock_le_leaf_count (2^M) 0 hk
    simp at h
    have bound : (NLAToomRootExecution.rootClock (2^M) 0:ℝ) ≤
        (NLAToomProductBackend.rootConstant (2^M):ℝ) := by exact_mod_cast h
    simp only [max_eq_left (by omega : 0 ≤ 1),Nat.cast_one,Real.one_rpow]
    apply bound.trans
    unfold productBase
    have h : (0:ℝ) ≤ ((NLAToomProductBackend.rootConstant (2^M)*(2^M)^2:ℕ):ℝ) := by positivity
    linarith
  · have hQ : 0 < Q := by omega
    have h := NLAToomBackendRuntime.rootClock_le_real_power M Q hM hQ
    change (NLAToomRootExecution.rootClock (2^M) Q:ℝ) ≤
      ((NLAToomProductBackend.rootConstant (2^M)*(2^M)^2:ℕ):ℝ)*(Q:ℝ)^exponent M at h
    rw [max_eq_right (by omega : 1 ≤ Q)]
    apply h.trans
    apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    unfold productBase
    have h : (0:ℝ) ≤ (NLAToomProductBackend.rootConstant (2^M):ℝ) := by positivity
    linarith

theorem productEnvelope_power_bound (M P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    (productEnvelope (2^M) P:ℝ) ≤ productConstant M*(P:ℝ)^exponent M := by
  have hp := exponent_ge_one M
  have basePos := productBase_positive M
  calc
    _ ≤ productBase M*(5*(P:ℝ))^exponent M := by
      apply cast_sup_le
      · positivity
      · intro Q hQ
        have range := Finset.mem_range.mp hQ
        have qBound : max 1 Q ≤ 5*P := by omega
        have powerBound := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (max 1 Q:ℕ))
          (by exact_mod_cast qBound : ((max 1 Q:ℕ):ℝ) ≤ 5*(P:ℝ)) (by linarith : 0 ≤ exponent M)
        exact (rootClock_bound_all M Q hM).trans (mul_le_mul_of_nonneg_left powerBound basePos.le)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (by positivity)]
      unfold productConstant
      ring

end NLAPolynomialHalfGcdProductGrowth
end
