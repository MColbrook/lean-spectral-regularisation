module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdClockBoundsWork

@[expose] public section

/-! Elementary logarithmic clipping for the literal local HGCD allowances.
No execution, product growth or asymptotic hypothesis is introduced here. -/

namespace NLAPolynomialHalfGcdLogBounds
open NLAPolynomialHalfGcdClockBounds

theorem quadratic_logs (P : ℕ) :
    Nat.clog 2 (P*P+1) ≤ 2*Nat.clog 2 (P+1) ∧
    Nat.clog 2 (3*(P*P)+1) ≤ 2*Nat.clog 2 (P+1)+2 := by
  let L := Nat.clog 2 (P+1)
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (P+1)
  have eq : 2^(2*L) = (2^L)^2 := by rw [Nat.mul_comm 2 L,pow_mul]
  have square : (P+1)^2 ≤ 2^(2*L) := by rw [eq];nlinarith
  have squarePlus : P*P+1 ≤ 2^(2*L) := by nlinarith only [square]
  have triple : 3*(P*P)+1 ≤ 2^(2*L+2) := by
    rw [pow_add]
    norm_num
    nlinarith only [square]
  exact ⟨(Nat.clog_le_iff_le_pow (by decide)).mpr squarePlus,
    (Nat.clog_le_iff_le_pow (by decide)).mpr triple⟩

theorem liftEnvelope_le (P : ℕ) : liftEnvelope P ≤ 176*Nat.clog 2 (P+1)+161 := by
  have logs := quadratic_logs P
  unfold liftEnvelope
  omega

theorem nodeLocal_ledger (radix B P : ℕ) :
    nodeLocal radix B P ≤
      (2*Nat.clog 2 (P+1)+26)*productEnvelope radix P+
      (192*Nat.clog 2 (P+1)+3316)*P+
      545*Nat.clog 2 (P+1)+682*Nat.clog 2 (B+1)+4590 := by
  have liftBound := liftEnvelope_le P
  have logs := (quadratic_logs P).1
  have sub : 2*P-1 ≤ 2*P := by omega
  dsimp only [nodeLocal,firstLocal,secondLocal,divisionLocal,entryLocal]
  nlinarith only [liftBound,logs,sub]

end NLAPolynomialHalfGcdLogBounds
