module

public import SpectralRegularisation.Implementation.RootBatchReferenceTauInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
/-- Integer comparisons implement exactly the least dyadic value at or
above the manuscript's real power n^(23/192), including equality. -/
theorem spatial_cutoff_real (n:ℕ) (positive:1≤n):
    (n:ℝ)^(23/192:ℝ)≤(spatialCutoff n:ℝ) ∧ (spatialCutoff n:ℝ)<2*(n:ℝ)^(23/192:ℝ):=by
  let x:ℝ:=(n:ℝ)^(23/192:ℝ)
  have xp:0≤x:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have xpow:x^192=(n:ℝ)^23:=by
    change ((n:ℝ)^(23/192:ℝ))^192=(n:ℝ)^23
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have bound: (n:ℝ)^23≤(spatialCutoff n:ℝ)^192:=by exact_mod_cast (spatial_cutoff_minimal n 0).1
  constructor
  · change x≤_;by_contra! less
    have strict:=pow_lt_pow_left₀ less (show (0:ℝ)≤spatialCutoff n by positivity) (by decide : 192≠0)
    rw [xpow] at strict;exact strict.not_ge bound
  · have large:1≤x:=Real.one_le_rpow (by exact_mod_cast positive) (by norm_num)
    change (spatialCutoff n:ℝ)<2*x
    unfold spatialCutoff
    cases e:tauExponent n with
    | zero=>simp only [pow_zero,Nat.cast_one];linarith
    | succ k=>
      have prev:(2^192:ℕ)^k<n^23:=Nat.pow_lt_of_lt_clog (show k<tauExponent n by omega)
      rw [←pow_mul,Nat.mul_comm 192 k,pow_mul] at prev
      have prev':((2:ℝ)^k)^192<(n:ℝ)^23:=by exact_mod_cast prev
      rw [←xpow] at prev'
      have small:(2:ℝ)^k<x:=by
        by_contra! big
        exact prev'.not_ge (pow_le_pow_left₀ xp big 192)
      rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      linarith
end NLARootBatch.MomentGeometry
end
