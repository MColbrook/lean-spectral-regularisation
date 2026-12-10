module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerMathWork
public import SpectralRegularisation.Implementation.RootInitialAdoptionPrecisionMathWork

@[expose] public section

/-! The two logarithms in the actual selector search depth.
The elementary natural<=2^natural bound is reused from the independently
reviewed Root46 precision mathematics, with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightMath

theorem depth_from_H6 (p : Parameters) (a : ℝ) (ha : a ≤ (H p)^6) :
    Nat.clog 2 (upperExponent a) ≤ 2048*p.n*p.L+2 := by
  let T : ℕ:=256*p.n*p.L
  let E : ℕ:=T^8
  have hT : 1 ≤ T := by
    have hn:=p.order
    have hL:=p.level_positive
    dsimp [T]
    nlinarith
  have hE : 1 ≤ E := one_le_pow₀ hT
  have hBase : ((2:ℝ)^E)^6=(4:ℝ)^(3*E) := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  have ha' : a ≤ (4:ℝ)^(3*E) := by
    change a ≤ ((2:ℝ)^E)^6 at ha
    exact ha.trans_eq hBase
  have hStrict : a < (4:ℝ)^(3*E+1) :=
    ha'.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hUpper : upperExponent a ≤ 3*E+1 := by
    by_contra h
    have hBefore:=upperExponent_before a (3*E+1) (by omega)
    exact (not_le_of_gt hStrict) hBefore
  have hPower : E ≤ 2^(8*T) := by
    calc
      E ≤ (2^T)^8 := Nat.pow_le_pow_left
        (NLARootInitialAdoptionPrecision.natural_le_two_power T) 8
      _ = 2^(8*T) := by rw [←pow_mul];congr 1;omega
  have hBound : upperExponent a ≤ 2^(8*T+2) := by
    calc
      _ ≤ 3*E+1 := hUpper
      _ ≤ 4*E := by omega
      _ ≤ 4*2^(8*T) := Nat.mul_le_mul_left 4 hPower
      _ = 2^(8*T+2) := by rw [pow_add];norm_num <;> omega
  have h:=Nat.clog_le_of_le_pow hBound
  simpa only [T,show 8*(256*p.n*p.L)+2=2048*p.n*p.L+2 by ring] using h

end NLARootLiteralFirstSelection
end
