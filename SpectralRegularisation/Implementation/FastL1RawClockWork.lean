module

public import SpectralRegularisation.Implementation.FastL1TreePowerWork

@[expose] public section

/-! Kernel-checked whole-controller clock arithmetic. The computed
ceil-log is compared with the exact approved clog2(n+1) convention. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawClock

theorem controller_clock_bound (n D ticks : ℕ) (hLog : D ≤ Nat.clog 2 (n+1))
    (hTime : ticks ≤ 20*n+3*D+51+4*(1000*(n+1)*(D+1)+1)+7) :
    ticks ≤ 5000*(n+1)*(Nat.clog 2 (n+1)+1) := by
  let A:=(n+1)*(D+1)
  have hExpand : A=n*D+n+D+1:=by dsimp only [A];ring
  have hN : n ≤ A:=by rw [hExpand];omega
  have hD : D ≤ A:=by rw [hExpand];omega
  have hOne : 1 ≤ A:=by rw [hExpand];omega
  have hReassoc : 1000*(n+1)*(D+1)=1000*A:=by simp only [A,Nat.mul_assoc]
  rw [hReassoc] at hTime
  have hN20:=Nat.mul_le_mul_left 20 hN
  have hD3:=Nat.mul_le_mul_left 3 hD
  have h62 : 62 ≤ 62*A:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 62 hOne
  have h85 : 20*n+3*D+62 ≤ 85*A:=by
    calc
      _ ≤ 20*A+3*A+62*A:=Nat.add_le_add (Nat.add_le_add hN20 hD3) h62
      _ = 85*A:=by ring
  have hCost : 20*n+3*D+51+4*(1000*A+1)+7=4000*A+(20*n+3*D+62):=by ring
  have hCoarse : ticks ≤ 5000*A:=by
    calc
      ticks ≤ 4000*A+(20*n+3*D+62):=by simpa only [hCost] using hTime
      _ ≤ 4000*A+85*A:=Nat.add_le_add_left h85 (4000*A)
      _ = 4085*A:=by ring
      _ ≤ 5000*A:=Nat.mul_le_mul_right A (by decide : 4085 ≤ 5000)
  have hMono : A ≤ (n+1)*(Nat.clog 2 (n+1)+1):=
    Nat.mul_le_mul_left (n+1) (Nat.add_le_add_right hLog 1)
  have hScaled:=Nat.mul_le_mul_left 5000 hMono
  simpa only [Nat.mul_assoc] using hCoarse.trans hScaled

end NLAFastL1RawClock
end
