module

public import SpectralRegularisation.Implementation.RootBatchQRSignCacheOriginalInputsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignedScatterClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open scoped BigOperators

theorem sign_build_group_price_le (n m b : ℕ) (n1 : 1≤n) (m1 : 1≤m) (b1 : 1≤b) :
    signBuildCachePrice n m b≤800*n*m*b:=by
  have dim : n+1≤2^n:=Nat.lt_two_pow_self
  have lg : Nat.clog 2 (n+1)≤n:=(Nat.clog_mono_right 2 dim).trans_eq (Nat.clog_pow 2 n (by decide))
  have sm : m≤n*m:=by simpa using Nat.mul_le_mul_right m n1
  have sn : n≤n*m:=by simpa using Nat.mul_le_mul_left n m1
  have mb : n*m≤n*m*b:=by simpa using Nat.mul_le_mul_left (n*m) b1
  have bn : b≤n*m*b:=by simpa using Nat.mul_le_mul_right b (m1.trans sm)
  have lm:=Nat.mul_le_mul_left m lg
  unfold signBuildCachePrice;nlinarith

theorem sign_build_cache_total {G : Type} [Fintype G] (n L : ℕ) (w b : G→ℕ) (n1 : 1≤n)
    (occupied : ∀ g,1≤w g) (bits : ∀ g,1≤b g) (mass : ∑ g,w g*b g≤322*n*L) :
    (∑ g,signBuildCachePrice n (w g) (b g))≤257600*n^2*L:=by
  calc _ ≤ ∑ g,800*n*(w g*b g):=by
          apply Finset.sum_le_sum;intro g _;simpa [Nat.mul_assoc] using sign_build_group_price_le n (w g) (b g) n1 (occupied g) (bits g)
       _ = 800*n*(∑ g,w g*b g):=by rw [Finset.mul_sum]
       _ ≤ 800*n*(322*n*L):=Nat.mul_le_mul_left _ mass
       _ = _:=by ring
end NLARootBatch.Packed
end
