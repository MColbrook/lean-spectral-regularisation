module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightMathWork

@[expose] public section

/-! Exact squaring-table depth and memory. The depth is specified by
clog of the first strict power4 upper bound; the program computes it
using repeated squaring and comparisons, without an integer-log input. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPowerMath
open NLAIndividualReferenceSelector NLAIndividualReferenceSelectorWeightMath

def depthFor (a : ℝ) : ℕ := Nat.clog 2 (upperExponent a)
def powerValue (j : ℕ) : ℝ := (4:ℝ)^(2^j)

def memoryAfter (old : ℕ → ℝ) (base : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => old
  | j+1 => Function.update (memoryAfter old base j) (base+j) (powerValue j)

theorem powerValue_zero : powerValue 0=4 := by norm_num [powerValue]

theorem powerValue_square (j : ℕ) : (powerValue j)^2=powerValue (j+1) := by
  simp only [powerValue,Nat.pow_succ,pow_mul]

theorem depth_upper (a : ℝ) : a<powerValue (depthFor a) := by
  have h:=upperExponent_spec a
  have hp : upperExponent a ≤ 2^depthFor a := Nat.le_pow_clog (by decide : 1<(2:ℕ)) _
  exact h.trans_le (pow_le_pow_right₀ (by norm_num) hp)

theorem depth_before (a : ℝ) (j : ℕ) (hj : j<depthFor a) : powerValue j ≤ a := by
  exact upperExponent_before a (2^j) (NLANaturalCeilLog.power_lt_before_clog _ _ hj)

theorem memoryAfter_frame (old : ℕ → ℝ) (base j a : ℕ)
    (hOutside : a<base ∨ base+j ≤ a) : memoryAfter old base j a=old a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hne : a≠base+j := by omega
    rw [memoryAfter,Function.update_of_ne hne]
    exact ih (by omega)

theorem memoryAfter_value (old : ℕ → ℝ) (base j i : ℕ) (hi : i<j) :
    memoryAfter old base j (base+i)=powerValue i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i=j
    · subst i
      simp only [memoryAfter,Function.update_self]
    · have hne : base+i≠base+j := by omega
      rw [memoryAfter,Function.update_of_ne hne]
      exact ih (by omega)

theorem depthFor_maxRatio (initial : DeterministicSpectralRegularisation.MachineState) :
    depthFor (maxRatio initial)=depth initial := rfl

end NLAIndividualReferenceSelectorPowerMath
end
