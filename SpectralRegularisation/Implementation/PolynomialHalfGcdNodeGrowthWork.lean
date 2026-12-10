module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdProductGrowthWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdLogBoundsWork

@[expose] public section

/-! Concrete local growth: every scalar, memory, control and product clock
from the literal node ledger is bounded here. No local-growth certificate
is assumed. The fixed Toom exponent may be arbitrarily close to one. -/

noncomputable section
namespace NLAPolynomialHalfGcdNodeGrowth
open NLAPolynomialHalfGcdClockBounds NLAPolynomialHalfGcdClockTree
open NLAPolynomialHalfGcdClockRate NLAPolynomialHalfGcdProductGrowth

def rateConstant (M : ℕ) : ℝ := 10000*(productConstant M+1)
def logWidth (B P : ℕ) : ℝ := (Nat.clog 2 (P+1):ℝ)+(Nat.clog 2 (B+1):ℝ)+1
def growth (M B P : ℕ) : ℝ := rateConstant M*logWidth B P

theorem rateConstant_positive (M : ℕ) : 0 < rateConstant M := by
  have h := productConstant_positive M
  unfold rateConstant
  positivity

theorem logWidth_positive (B P : ℕ) : 0 < logWidth B P := by unfold logWidth;positivity

theorem growth_nonnegative (M B P : ℕ) : 0 ≤ growth M B P :=
  (mul_pos (rateConstant_positive M) (logWidth_positive B P)).le

theorem growth_monotone (M B : ℕ) : Monotone (growth M B) := by
  intro P Q h
  unfold growth
  apply mul_le_mul_of_nonneg_left ?_ (rateConstant_positive M).le
  have logs := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) (Nat.add_le_add_right h 1)
  have logsReal : (Nat.clog 2 (P+1):ℝ) ≤ (Nat.clog 2 (Q+1):ℝ) := by exact_mod_cast logs
  unfold logWidth
  linarith

theorem nodeLocal_growth (M B P : ℕ) (hM : 0 < M) (hP : 0 < P) :
    (nodeLocal (2^M) B P:ℝ) ≤ growth M B P*(P:ℝ)^exponent M := by
  let L : ℝ := Nat.clog 2 (P+1)
  let D : ℝ := Nat.clog 2 (B+1)
  let A := logWidth B P
  let R := (P:ℝ)^exponent M
  let E : ℝ := productEnvelope (2^M) P
  have lPos : 0 ≤ L := by dsimp [L];positivity
  have dPos : 0 ≤ D := by dsimp [D];positivity
  have aEq : A=L+D+1 := rfl
  have aPos : 0 ≤ A := (logWidth_positive B P).le
  have ePos : 0 ≤ E := by dsimp [E];positivity
  have rPos : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have exponentOne := exponent_ge_one M
  have pOne : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have rOne : 1 ≤ R := Real.one_le_rpow pOne (by linarith)
  have pPower : (P:ℝ) ≤ R := by
    have factor := NLARecursionLevelBudget.rpow_linear_factor (P:ℝ) (exponent M) (by positivity) exponentOne
    have factorOne := Real.one_le_rpow pOne (by linarith : 0 ≤ exponent M-1)
    calc
      (P:ℝ) ≤ (P:ℝ)*(P:ℝ)^(exponent M-1) := le_mul_of_one_le_right (by positivity) factorOne
      _ = R := factor.symm
  have productGrowth : E ≤ productConstant M*R := productEnvelope_power_bound M P hM hP
  have ledger := (Nat.cast_le (α := ℝ)).mpr (NLAPolynomialHalfGcdLogBounds.nodeLocal_ledger (2^M) B P)
  push_cast at ledger
  change (nodeLocal (2^M) B P:ℝ) ≤ (2*L+26)*E+(192*L+3316)*(P:ℝ)+545*L+682*D+4590 at ledger
  have c1 : 2*L+26 ≤ 28*A := by linarith
  have c2 : 192*L+3316 ≤ 3508*A := by linarith
  have c3 : 545*L+682*D+4590 ≤ 6000*A := by linarith
  have term1 : (2*L+26)*E ≤ 28*A*(productConstant M*R) :=
    (mul_le_mul_of_nonneg_right c1 ePos).trans (mul_le_mul_of_nonneg_left productGrowth (by positivity))
  have term2 : (192*L+3316)*(P:ℝ) ≤ 3508*A*R :=
    (mul_le_mul_of_nonneg_right c2 (by positivity)).trans (mul_le_mul_of_nonneg_left pPower (by positivity))
  have term3 : 545*L+682*D+4590 ≤ 6000*A*R :=
    c3.trans (le_mul_of_one_le_right (by positivity) rOne)
  have coefficient : 28*productConstant M+9508 ≤ rateConstant M := by
    have cp := productConstant_positive M
    unfold rateConstant
    linarith
  change (nodeLocal (2^M) B P:ℝ) ≤ rateConstant M*A*R
  calc
    _ ≤ 28*A*(productConstant M*R)+3508*A*R+6000*A*R := by linarith only [ledger,term1,term2,term3]
    _ = (28*productConstant M+9508)*A*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient aPos) rPos

theorem clockTree_power_bound (M B P : ℕ) (hM : 0 < M) :
    (clockTree (2^M) B P:ℝ) ≤ rateConstant M*(logWidth B P)^2*(P:ℝ)^exponent M := by
  have tree := clockTree_rate (2^M) B (exponent M) (exponent_ge_one M) (growth M B)
    (growth_nonnegative M B) (growth_monotone M B) (fun n hn => nodeLocal_growth M B n hM hn) P
  have logMono := Nat.clog_mono (by decide : 1 < 2) (by omega : 2 ≤ 2) (Nat.le_succ P)
  have logReal : (Nat.clog 2 P:ℝ) ≤ (Nat.clog 2 (P+1):ℝ) := by exact_mod_cast logMono
  have logs : (Nat.clog 2 P:ℝ)+1 ≤ logWidth B P := by
    unfold logWidth
    have h : (0:ℝ) ≤ (Nat.clog 2 (B+1):ℝ) := by positivity
    linarith
  calc
    _ ≤ growth M B P*logWidth B P*(P:ℝ)^exponent M :=
      tree.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logs (growth_nonnegative M B P)) (Real.rpow_nonneg (by positivity) _))
    _ = _ := by unfold growth;ring

end NLAPolynomialHalfGcdNodeGrowth
end
