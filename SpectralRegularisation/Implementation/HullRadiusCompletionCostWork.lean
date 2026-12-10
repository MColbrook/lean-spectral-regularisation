module

/- Combine the charged zero-prefix, return and full-edge clocks. -/
public import SpectralRegularisation.Implementation.RootRadiusCostWork

@[expose] public section

noncomputable section
namespace NLAHullRadiusCompletionCost

theorem joined_clock_bound (k m B tz ta : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (hZero : tz ≤ 6*k+11*Nat.clog 2 (k+1)+13*Nat.clog 2 (B+4)+53)
    (hArray : ta ≤ 28000*m*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2) :
    tz+1+ta ≤ 30000*m*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 := by
  let S := Nat.clog 2 m+Nat.clog 2 (B+2)+1
  have hPower : m ≤ 2^Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have hKPower : k+1 ≤ 2^(Nat.clog 2 m+1) := by rw [pow_succ];omega
  have hK : Nat.clog 2 (k+1) ≤ Nat.clog 2 m+1 := Nat.clog_le_of_le_pow hKPower
  have hB := NLARootRadiusCost.threshold_depth_bound B
  have hS : 1 ≤ S := by dsimp [S];omega
  have hSquare : S ≤ S^2 := by nlinarith only [hS]
  have hS2 : 1 ≤ S^2 := by nlinarith only [hS]
  have hMScale : m ≤ m*S^2 := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hS2
  have hS2Scale : S^2 ≤ m*S^2 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (S^2) (show 1 ≤ m by omega)
  have hSScale : S ≤ m*S^2 := hSquare.trans hS2Scale
  have hOne : 1 ≤ m*S^2 := hS2.trans hS2Scale
  have hLog : Nat.clog 2 (B+2) ≤ S := by dsimp [S];omega
  have hLogM : Nat.clog 2 m ≤ S := by dsimp [S];omega
  have hZeroBound : tz ≤ 6*m+24*S+77 := by omega
  change ta ≤ 28000*m*S^2 at hArray
  change tz+1+ta ≤ 30000*m*S^2
  nlinarith only [hArray,hZeroBound,hMScale,hSScale,hOne]

end NLAHullRadiusCompletionCost
end
