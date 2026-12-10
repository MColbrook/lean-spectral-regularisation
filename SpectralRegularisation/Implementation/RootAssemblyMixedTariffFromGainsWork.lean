module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference

/-- Cost per unit of potential for the two modes of a large reference. The
two full-batch materializations together may cost up to k phase tariffs. -/
def rateByGain (individual phase : ℝ) (n m : ℕ) : ℝ :=
  max (100*individual/(n:ℝ)) (100*phase/(m:ℝ))

theorem individual_paid_by_gain {n m : ℕ} (pos : 0 < n) {individual phase delta ticks : ℝ}
    (i0 : 0 ≤ individual) (clock : ticks ≤ individual) (gain : (n:ℝ)/100 ≤ delta) :
    ticks ≤ rateByGain individual phase n m*delta := by
  have npos : (0:ℝ)<n := by exact_mod_cast pos
  have iRate : 100*individual/(n:ℝ)  ≤  rateByGain individual phase n m := le_max_left _ _
  have r0 : 0 ≤ 100*individual/(n:ℝ) := by positivity
  calc
    ticks ≤ individual:=clock
    _=(100*individual/(n:ℝ))*((n:ℝ)/100):=by field_simp <;> ring
    _ ≤ rateByGain individual phase n m*delta:=mul_le_mul iRate gain (by positivity) (r0.trans iRate)

theorem complete_batch_paid_by_gain {n m k : ℕ} (pos : 0 < m) {individual phase delta ticks : ℝ}
    (p0 : 0 ≤ phase) (clock : ticks ≤ 2*(k:ℝ)*phase) (gain : (k:ℝ)*(m:ℝ)/50 ≤ delta) :
    ticks ≤ rateByGain individual phase n m*delta := by
  have mpos : (0:ℝ)<m := by exact_mod_cast pos
  have pRate : 100*phase/(m:ℝ) ≤ rateByGain individual phase n m := le_max_right _ _
  have non : 0 ≤ 100*phase/(m:ℝ) := by positivity
  calc
    ticks ≤ 2*(k:ℝ)*phase:=clock
    _=(100*phase/(m:ℝ))*((k:ℝ)*(m:ℝ)/50):=by field_simp <;> ring
    _ ≤ rateByGain individual phase n m*delta:=mul_le_mul pRate gain (by positivity) (non.trans pRate)

theorem early_batch_paid_by_gain {n m q : ℕ} (pos : 0 < m) {individual phase delta ticks finalBill : ℝ}
    (p0 : 0 ≤ phase) (clock : ticks ≤ finalBill+(q:ℝ)*phase)
    (gain : (q:ℝ)*(m:ℝ)/25-1/2 ≤ delta) :
    ticks ≤ finalBill+rateByGain individual phase n m*(delta+2) := by
  have qpos : 0 ≤ (q:ℝ)*phase := mul_nonneg (Nat.cast_nonneg _) p0
  have gain' : (q:ℝ)*(m:ℝ)/50 ≤ delta+2 := by nlinarith only [gain,mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (Nat.cast_nonneg m (α:=ℝ))]
  have hb := complete_batch_paid_by_gain (n:=n) (k:=q) pos (individual:=individual) p0 (by linarith only [qpos] : (q:ℝ)*phase ≤ 2*q*phase) gain'
  linarith only [clock,hb]
end NLARootBatch.MixedReference
end
