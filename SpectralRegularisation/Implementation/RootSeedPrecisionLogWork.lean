module

public import SpectralRegularisation.Implementation.RootSeedOriginalLogWork
public import SpectralRegularisation.Implementation.RootSeedActualRootBoundsWork
public import SpectralRegularisation.Implementation.RootRecursionLogSizeWork

@[expose] public section

/-! Exact natural logarithm bounds for the seed root routine's actual
precision polynomial. An arena bound is an explicit internal storage
obligation; these inequalities do not assume or assert a Main clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrecisionLog
open NLARootSeedActualRootBounds NLARootRecursionLogSize

theorem level_successor_le_power (L : ℕ) : L+1 ≤ 2^(L+1) := by
  have h := NLARootRealDyadicCount.nat_le_two_pow (L+1)
  exact_mod_cast h

theorem seed_bits_power (n L : ℕ) (hL : 1 ≤ L) (hn : n ≤ 2^L) :
    seedBits n L ≤ 2^(88*L) := by
  have hP := level_successor_le_power L
  have hBase : 256*n*(L+1) ≤ 2^8*2^L*2^(L+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 256 hn) hP
  have hPow := Nat.pow_le_pow_left hBase 8
  have hEq : (2^8*2^L*2^(L+1))^8=2^((9+2*L)*8) := by
    rw [←pow_add,←pow_add,←pow_mul]
    congr 1
    ring
  rw [hEq] at hPow
  exact hPow.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem seed_bits_clog (n L : ℕ) (hL : 1 ≤ L) (hn : n ≤ 2^L) :
    Nat.clog 2 (seedBits n L+1) ≤ 89*L := by
  have hb := seed_bits_power n L hL hn
  have hp : 1 ≤ (2:ℕ)^(88*L) := one_le_pow₀ (by decide)
  have hPlus : seedBits n L+1 ≤ 2^(89*L) := by
    calc
      _ ≤ 2^(88*L)+2^(88*L) := by omega
      _=2^(88*L+1) := by rw [pow_succ];omega
      _ ≤ 2^(89*L) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.clog_le_of_le_pow hPlus

theorem inputLog_bound (n L arena A : ℕ) (hL : 1 ≤ L) (hn : n ≤ 2^L)
    (hArena : arena+1 ≤ 2^(A*L)) :
    inputLog n (seedBits n L) arena ≤ (A+100)*L := by
  let e := (A+88)*L
  have hE1 : L ≤ e := by dsimp only [e];nlinarith only [Nat.zero_le (A*L)]
  have hE2 : 88*L ≤ e := by dsimp only [e];nlinarith only [Nat.zero_le (A*L)]
  have hEA : A*L ≤ e := by dsimp only [e];nlinarith only [Nat.zero_le L]
  have hN : n ≤ 2^e := hn.trans (Nat.pow_le_pow_right (by decide) hE1)
  have hB : seedBits n L ≤ 2^e :=
    (seed_bits_power n L hL hn).trans (Nat.pow_le_pow_right (by decide) hE2)
  have hAr : arena+1 ≤ 2^e := hArena.trans (Nat.pow_le_pow_right (by decide) hEA)
  have hOne : 1 ≤ (2:ℕ)^e := one_le_pow₀ (by decide)
  have hSum : n+seedBits n L+arena+3 ≤ 2^(e+3) := by
    rw [pow_add]
    norm_num
    omega
  have hLog := Nat.clog_le_of_le_pow hSum
  unfold inputLog
  have hExp : e+3+1 ≤ (A+100)*L := by dsimp only [e];nlinarith only [hL]
  omega

end NLARootSeedPrecisionLog
end
