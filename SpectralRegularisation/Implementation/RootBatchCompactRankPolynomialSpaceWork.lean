module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutInitializeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage

theorem compact_word_bound {n r l k : ℕ} (rk : r≤k+1)(lk : l≤k+1)(dim : k+1≤n) :
    compactWords n r l ≤ 16*n*(k+1) := by
  have nr:=Nat.mul_le_mul_left n rk
  have nl:=Nat.mul_le_mul_left n lk
  have rl:=Nat.mul_le_mul rk lk
  have sq:=Nat.mul_le_mul_right (k+1) dim
  have nn : n≤n*(k+1):=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (by omega : 1≤k+1)
  unfold compactWords
  rw [Nat.mul_assoc 16 n (k+1)]
  omega

theorem original_rank_compact_front {anchor addr front n k r l N : ℕ} (groups : N≤n) (dim : k+1≤n)
    (rk : r≤k+1)(lk : l≤k+1)
    (address : addr ≤ anchor+2*(N*(200*(n+1)^2))+1000*(n+1)*(k+2))
    (endAt : front=addr+2*n+compactWords n r l) :
    front ≤ anchor+1500*(n+1)^3 := by
  have words:=compact_word_bound rk lk dim
  have g:=Nat.mul_le_mul_right (200*(n+1)^2) groups
  have rate : k+2 ≤ n+1 := by omega
  have t:=Nat.mul_le_mul_left (1000*(n+1)) rate
  have small:=Nat.mul_le_mul_left (16*n) dim
  have sq:=Nat.mul_le_mul_right ((n+1)^2) (by omega : 1≤n+1)
  simp only [one_mul] at sq
  rw [endAt]
  calc
    _ ≤ anchor+2*(n*(200*(n+1)^2))+1000*(n+1)*(n+1)+2*n+16*n*n := by omega
    _ ≤ anchor+1500*(n+1)^3 := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
end NLARootBatch.RankStorage
end
