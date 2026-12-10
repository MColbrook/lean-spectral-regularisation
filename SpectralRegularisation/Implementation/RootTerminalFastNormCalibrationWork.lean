module

public import SpectralRegularisation.Implementation.RootTerminalNormWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerMathWork

@[expose] public section

/-! Binary calibration for the two-sided row/column energy window. The dyadic
powers are the repeated-squaring table of IndividualReferenceSelectorPowerMathWork.
The calibrated upper scale can feed the three refinements in RootTerminalNormWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm

def factor (j : ℕ) : ℝ := (2:ℝ)^(2^j)

def descend (energy : ℝ) : ℕ → ℝ → ℝ
  | 0, d => d
  | j+1, d =>
    let f := factor j
    descend energy j (if (d*f)^2 ≤ energy then d*f else d)

theorem factor_pos (j : ℕ) : 0 < factor j := by unfold factor; positivity

theorem factor_square (j : ℕ) :
    (factor j)^2 = NLAIndividualReferenceSelectorPowerMath.powerValue j := by
  unfold factor NLAIndividualReferenceSelectorPowerMath.powerValue
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem descend_spec (energy : ℝ) (k : ℕ) (d : ℝ) (pos : 0<d)
    (low : d^2≤energy)
    (high : energy≤d^2*NLAIndividualReferenceSelectorPowerMath.powerValue k) :
    0<descend energy k d ∧ (descend energy k d)^2≤energy ∧
      energy≤4*(descend energy k d)^2 := by
  induction k generalizing d with
  | zero =>
    exact ⟨pos,low,by simpa [descend,NLAIndividualReferenceSelectorPowerMath.powerValue,
      mul_comm] using high⟩
  | succ j ih =>
    rw [descend]
    split_ifs with accept
    · apply ih _ (mul_pos pos (factor_pos j)) accept
      rw [mul_pow,factor_square,←NLAIndividualReferenceSelectorPowerMath.powerValue_square] at *
      convert high using 1; ring
    · apply ih _ pos low
      have before := le_of_not_ge accept
      simpa [mul_pow,factor_square] using before

theorem unit_calibration {a : ℝ} {k : ℕ} (one : 1≤a)
    (bound : a≤NLAIndividualReferenceSelectorPowerMath.powerValue k) :
    let d:=descend a k 1
    0<d ∧ d^2≤a ∧ a≤4*d^2 := by
  exact descend_spec a k 1 (by norm_num) (by simpa using one) (by simpa using bound)

theorem calibration_depth {b : ℕ} :
    (4:ℝ)^b≤NLAIndividualReferenceSelectorPowerMath.powerValue (Nat.clog 2 (b+1)) := by
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.le_succ b).trans (Nat.le_pow_clog (by decide) _)

theorem energy_calibration {x : ℝ} {b : ℕ} (positive : 0<x)
    (upper : x≤(4:ℝ)^b) (lower : 1≤(4:ℝ)^b*x) :
    let k:=Nat.clog 2 (b+1)
    let estimate := if 1≤x then 2*descend x k 1 else (descend x⁻¹ k 1)⁻¹
    0<estimate ∧ x≤estimate^2 ∧ estimate^2≤4*x := by
  intro k estimate
  dsimp only [estimate]
  split_ifs with unit
  · obtain ⟨dp,dl,du⟩:=unit_calibration unit (upper.trans calibration_depth)
    exact ⟨by positivity,by nlinarith,by nlinarith⟩
  · have inverted : 1≤x⁻¹ := (one_le_inv₀ positive).2 (le_of_not_ge unit)
    have ub : x⁻¹≤(4:ℝ)^b := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ positive).2 lower
    obtain ⟨dp,dl,du⟩:=unit_calibration inverted (ub.trans calibration_depth)
    have h := sq_pos_of_pos dp
    rw [inv_pow]
    refine ⟨inv_pos.mpr dp,?_,?_⟩
    · rw [inv_eq_one_div,le_div_iff₀ h]
      rw [inv_eq_one_div,le_div_iff₀ positive] at dl
      simpa only [one_div,mul_comm] using dl
    · rw [inv_eq_one_div,div_le_iff₀ h]
      rw [inv_eq_one_div,div_le_iff₀ positive] at du
      simpa only [one_div,mul_assoc,mul_left_comm,mul_comm] using du

#print axioms descend_spec
#print axioms energy_calibration
end NLARootTerminalFastNorm
end
