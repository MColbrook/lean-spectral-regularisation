module

public import SpectralRegularisation.Implementation.RootSeedPrecisionLogWork
public import SpectralRegularisation.Implementation.RootCirclePreparationProgramWork

@[expose] public section

/-! Convert an actual allocator's polynomial frontier bound into the exact
dyadic arena bound used by the seed root budget. K and degree are fixed
before runtime; the frontier premise is an internal allocation obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedArenaLog

theorem dimension_successor_power (n L : ℕ) (hn : n ≤ 2^L) : n+1 ≤ 2^(L+1) := by
  have hOne : 1 ≤ (2:ℕ)^L := one_le_pow₀ (by decide)
  rw [pow_succ]
  omega

theorem polynomial_frontier_power (n L frontier K degree : ℕ)
    (hL : 1 ≤ L) (hn : n ≤ 2^L) (hFront : frontier+1 ≤ K*(n+1)^degree) :
    frontier+1 ≤ 2^((K+2*degree)*L) := by
  have hK : K ≤ 2^K := by exact_mod_cast NLARootRealDyadicCount.nat_le_two_pow K
  have hN : n+1 ≤ 2^(2*L) := (dimension_successor_power n L hn).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hPower := Nat.pow_le_pow_left hN degree
  have hKL : K ≤ K*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hL
  calc
    _ ≤ K*(n+1)^degree := hFront
    _ ≤ 2^K*(2^(2*L))^degree := Nat.mul_le_mul hK hPower
    _=2^(K+2*degree*L) := by rw [←pow_mul,←pow_add];congr 1;ring
    _ ≤ 2^((K+2*degree)*L) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hKL])

theorem preparation_frontier_polynomial (n frontier K degree : ℕ) (hd : 1 ≤ degree)
    (hFront : frontier+1 ≤ K*(n+1)^degree) :
    NLARootCirclePreparationProgram.workspaceEnd 2 n frontier+1 ≤ (K+144)*(n+1)^degree := by
  have hN : n+1 ≤ (n+1)^degree := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ n+1 by omega) hd
  unfold NLARootCirclePreparationProgram.workspaceEnd
  norm_num
  nlinarith only [hFront,hN]

theorem preparation_frontier_power (n L frontier K degree : ℕ)
    (hL : 1 ≤ L) (hn : n ≤ 2^L) (hd : 1 ≤ degree)
    (hFront : frontier+1 ≤ K*(n+1)^degree) :
    NLARootCirclePreparationProgram.workspaceEnd 2 n frontier+1 ≤ 2^((K+144+2*degree)*L) :=
  polynomial_frontier_power n L _ (K+144) degree hL hn
    (preparation_frontier_polynomial n frontier K degree hd hFront)

end NLARootSeedArenaLog
end
