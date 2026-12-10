module

public import SpectralRegularisation.Implementation.RootRadiusCostWork

@[expose] public section

noncomputable section

namespace NLAHullEdgeRadiusCost

open NLARootRadiusCost

theorem clog_succ_bound (m : ℕ) (hm : 1 ≤ m) : Nat.clog 2 (m+1) ≤ Nat.clog 2 m+1 := by
  apply NLANaturalCeilLog.clog_le_of_le_power
  have h := Nat.le_pow_clog (by decide : 1 < 2) m
  rw [pow_succ]
  omega

theorem edge_cost_log_bound (i j N m B : ℕ) (hi : i ≤ m) (hj : j ≤ m) (hm : 2 ≤ m)
    (hN : N < 2^39*m^3) :
    11*(Nat.clog 2 (i+1)+Nat.clog 2 (j+1))+40+scalarCost (2*(j-i)*N) m B ≤
      27000*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 := by
  let S := Nat.clog 2 m+Nat.clog 2 (B+2)+1
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hSquare : S ≤ S^2 := by simpa [pow_two] using Nat.mul_le_mul_left S hS
  have hI := Nat.clog_mono_right 2 (Nat.add_le_add_right hi 1)
  have hJ := Nat.clog_mono_right 2 (Nat.add_le_add_right hj 1)
  have hSucc := clog_succ_bound m (by omega)
  have hScalar := edge_scalarCost_log_bound m B (j-i) N hm ((Nat.sub_le j i).trans hj) hN
  have hLog : Nat.clog 2 m+1 ≤ S := by dsimp [S]; omega
  change scalarCost (2*(j-i)*N) m B ≤ 26000*S^2 at hScalar
  change _ ≤ 27000*S^2
  nlinarith

end NLAHullEdgeRadiusCost

end
