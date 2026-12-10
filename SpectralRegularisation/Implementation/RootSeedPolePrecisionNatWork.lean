module

public import SpectralRegularisation.Implementation.RootSeedCoefficientEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPolePrecision

theorem successor_le_two_pow (n : ℕ) : n+1 ≤ 2^n :=
  Nat.succ_le_iff.mpr (Nat.lt_two_pow_self (n := n))

theorem inverse_exponent_bound (n L : ℕ) :
    16*n*n+L*(n*(n-1)/2) ≤ 17*n*n*(L+1) := by
  have hd : n*(n-1)/2 ≤ n*n :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hh := Nat.mul_le_mul_left L hd
  nlinarith [Nat.zero_le (L*n*n)]

theorem threshold_margin (n L : ℕ) (hn : 2 ≤ n) :
    17*n*n*(L+1)+L+3 ≤ 18*n*n*(L+1) := by
  have hSquare : 4 ≤ n*n := by nlinarith
  have hMul := Nat.mul_le_mul_right (L+1) hSquare
  nlinarith

theorem bits_dominate_jitter (n L : ℕ) (hn : 2 ≤ n) :
    64*n*n*(L+1) ≤ (256*n*(L+1))^8 := by
  have hp : 0 < 256*n*(L+1) := by positivity
  have hPow : (256*n*(L+1))^2 ≤ (256*n*(L+1))^8 :=
    Nat.pow_le_pow_right hp (by decide)
  have hBase : 64*n*n*(L+1) ≤ (256*n*(L+1))^2 := by
    nlinarith [Nat.zero_le (n*n*L),Nat.zero_le (n*n*L*L)]
  exact hBase.trans hPow

theorem jitter_term_margin (n L : ℕ) (hn : 2 ≤ n) :
    4*n+(18*n*n*(L+1)+2) ≤ 64*n*n*(L+1) := by
  have hSquare : n ≤ n*n := by nlinarith
  have hScale : n*n ≤ n*n*(L+1) := by nlinarith [Nat.zero_le (n*n*L)]
  have hTotal := hSquare.trans hScale
  nlinarith

theorem root_term_margin (n L : ℕ) (hn : 2 ≤ n) :
    2*n+(18*n*n*(L+1)+2) ≤ (256*n*(L+1))^8 := by
  have hj := jitter_term_margin n L hn
  have hb := bits_dominate_jitter n L hn
  omega

end NLARootSeedPolePrecision
end
