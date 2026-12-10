module

/- Attributed source port of BatchedCoreStoppedScheduleWork; original pinned source SHA256 a873f7baab02a5c0097cfdbd8b7bc1e0d89642aae086bd2c7505469f667c9c46. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedDataWork

@[expose] public section

/-! Ghost arithmetic for the actual addition/comparison halving loop. No
depth, logarithm or division oracle is read by the stopped program. -/
namespace NLAFFTClientBatchedCoreStoppedSchedule

theorem dyadic_half (d : ℕ) : 2^(d+1)=2*(2^d) := by rw [pow_succ];omega

theorem dyadic_mass_next (g d initial : ℕ) (hm : g*2^(d+1)=initial) :
    (2*g)*2^d=initial := by rw [dyadic_half] at hm;nlinarith only [hm]

theorem terminal_stops (alpha g initial : ℕ) (ha : alpha ≤ initial) (hm : g*2^0=initial) :
    ¬2*g<alpha := by
  simp only [pow_zero,Nat.mul_one] at hm
  omega

theorem level_budget_next (level h initial : ℕ) (hh : 0<h) (hb : level+2*h ≤ initial+1) :
    level+1+h ≤ initial+1 := by omega

theorem positive_dyadic (d : ℕ) : 0<(2:ℕ)^d := by positivity

theorem depth_reservation (d : ℕ) : d ≤ (2:ℕ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp:=positive_dyadic d
    rw [dyadic_half]
    omega

def halvingClock : ℕ → ℕ
  | 0 => 0
  | d+1 => 3*2^d+8+halvingClock d

theorem halvingClock_exact (d : ℕ) : halvingClock d+3=3*2^d+8*d := by
  induction d with
  | zero => simp [halvingClock]
  | succ d ih =>
    rw [halvingClock,dyadic_half]
    omega

end NLAFFTClientBatchedCoreStoppedSchedule
