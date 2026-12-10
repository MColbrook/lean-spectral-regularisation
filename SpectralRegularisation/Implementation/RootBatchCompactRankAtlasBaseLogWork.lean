module

public import SpectralRegularisation.Implementation.RootBatchCompactRankPolynomialSpaceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
theorem rank_anchor_address_log {n L anchor front : ℕ} (dim : 1≤n)(budget : Nat.clog 2 (2*n)≤L)
    (room : front≤anchor+1900*(n+1)^3) :
    Nat.clog 2 (front+1)≤Nat.clog 2 (anchor+1)+3*L+11 := by
  let P : ℕ:=2^L
  have p : n+1≤P := (by omega : n+1≤2*n).trans ((Nat.le_pow_clog (by decide : 1<2) (2*n)).trans (Nat.pow_le_pow_right (by decide) budget))
  have p3 : (n+1)^3≤P^3 := Nat.pow_le_pow_left p _
  have ge : 1≤P^3 := Nat.succ_le_of_lt (by dsimp [P];positivity)
  have frontP : front+1≤(anchor+1)*2048*P^3 := by
    have mul:=Nat.mul_le_mul_right (2048*P^3) (by omega : 1≤anchor+1)
    have spare:=Nat.mul_le_mul_left anchor ge
    simp only [one_mul,mul_one] at mul spare
    nlinarith only [room,p3,ge,spare,Nat.zero_le (anchor*P^3)]
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (anchor+1)*2048*P^3:=frontP
    _ ≤ 2^(Nat.clog 2 (anchor+1))*2^11*(2^L)^3:=by
      change (anchor+1)*2048*(2^L)^3≤_
      gcongr
      · exact Nat.le_pow_clog (by decide) _
      · norm_num
    _ = _ := by
      rw [←pow_mul,←pow_add,←pow_add]
      congr 1;omega

theorem compact_low_base_log {n L anchor front B : ℕ} (dim : 1≤n)(budget : Nat.clog 2 (2*n)≤L)
    (rank : front≤anchor+1500*(n+1)^3)(bothLow : B≤front+400*(n+1)^2) :
    Nat.clog 2 (B+1)≤Nat.clog 2 (anchor+1)+3*L+11 := by
  apply rank_anchor_address_log dim budget
  have smaller := Nat.mul_le_mul_right ((n+1)^2) (by omega : 1≤n+1)
  simp only [one_mul] at smaller
  nlinarith only [rank,bothLow,smaller]
end NLARootBatch.RankStorage
end
