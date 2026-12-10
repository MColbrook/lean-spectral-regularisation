module

public import SpectralRegularisation.Implementation.RootRadiusGridWork

@[expose] public section

noncomputable section

namespace NLARootRadiusCost

open NLARootRadiusGrid

def positiveCost (p m B : ℕ) : ℕ :=
  (Nat.clog 2 (B+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+9)+
    gridDepth m*(13*Nat.clog 2 (p+1)+23)+45

def scalarCost (p m B : ℕ) : ℕ :=
  positiveCost p m B+13*Nat.clog 2 (B+4)+13*Nat.clog 2 (p+1)+34

theorem threshold_depth_bound (B : ℕ) : Nat.clog 2 (B+4) ≤ 1+Nat.clog 2 (B+2) := by
  apply NLANaturalCeilLog.clog_le_of_le_power
  have hB : B+2 ≤ 2^(Nat.clog 2 (B+2)) := Nat.le_pow_clog (by decide) _
  rw [pow_add]
  norm_num
  omega

theorem positiveCost_log_bound (p m B : ℕ)
    (hP : Nat.clog 2 (p+1) ≤ 40+4*Nat.clog 2 m) :
    positiveCost p m B ≤ 25000*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 := by
  have hC := paper_coarse_depth_bound B
  have hG := NLANaturalCeilLog.root_grid_depth_bound m
  change gridDepth m ≤ 37+2*Nat.clog 2 m at hG
  calc
    positiveCost p m B ≤
        (3+Nat.clog 2 (B+2)+1)*(13*(40+4*Nat.clog 2 m)+27)+3*(3+Nat.clog 2 (B+2))+
          (37+2*Nat.clog 2 m)*(13*(40+4*Nat.clog 2 m)+23)+45 := by
      unfold positiveCost
      gcongr
    _ ≤ _ := by
      nlinarith [Nat.zero_le ((Nat.clog 2 m)^2),Nat.zero_le ((Nat.clog 2 (B+2))^2),
        Nat.zero_le (Nat.clog 2 m*Nat.clog 2 (B+2))]

theorem scalarCost_log_bound (p m B : ℕ)
    (hP : Nat.clog 2 (p+1) ≤ 40+4*Nat.clog 2 m) :
    scalarCost p m B ≤ 26000*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 := by
  let S := Nat.clog 2 m+Nat.clog 2 (B+2)+1
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hSquare : S ≤ S^2 := by simpa [pow_two] using Nat.mul_le_mul_left S hS
  have hPos := positiveCost_log_bound p m B hP
  have hDepth := threshold_depth_bound B
  have hSmall : Nat.clog 2 m+Nat.clog 2 (B+2) < S := by dsimp [S]; omega
  change positiveCost p m B ≤ 25000*S^2 at hPos
  change scalarCost p m B ≤ 26000*S^2
  unfold scalarCost
  nlinarith

theorem edge_scalarCost_log_bound (m B k N : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (hN : N < 2^39*m^3) :
    scalarCost (2*k*N) m B ≤ 26000*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 :=
  scalarCost_log_bound _ m B (edge_power_depth_bound m k N hm hk hN)

end NLARootRadiusCost

end
