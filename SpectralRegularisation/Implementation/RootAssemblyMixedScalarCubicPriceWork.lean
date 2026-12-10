module

public import SpectralRegularisation.Implementation.RootAssemblyMixedTariffFromGainsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference

theorem mixed_scalar_cubic_tariff (n m L:ℕ) (n1:1≤n) (m1:1≤m) (L1:1≤L) (I P B i phase bill:ℝ)
    (hi:0≤I) (hp:0≤P) (hb:0≤B)
    (ic:i≤I*(n:ℝ)^2*(L:ℝ)^11)
    (pc:phase≤P*(n:ℝ)*(m:ℝ)*(L:ℝ)^11)
    (bc:bill≤B*(n:ℝ)^3*(L:ℝ)^12):
    rateByGain i phase n m*(2*(n:ℝ)^2*(L:ℝ)+4)+bill+6000400*((n:ℝ)+1)^2*(L:ℝ)+11≤
      (600*max I P+B+24001611)*(n:ℝ)^3*(L:ℝ)^12 :=by
  have N:(1:ℝ)≤n:=by exact_mod_cast n1
  have M:(1:ℝ)≤m:=by exact_mod_cast m1
  have H:(1:ℝ)≤L:=by exact_mod_cast L1
  have nPos:(0:ℝ)<n:=by linarith
  have mPos:(0:ℝ)<m:=by linarith
  have lPos:(0:ℝ)≤L:=Nat.cast_nonneg _
  have iMax:=le_max_left I P
  have pMax:=le_max_right I P
  have cap:rateByGain i phase n m≤100*max I P*(n:ℝ)*(L:ℝ)^11:=by
    apply max_le
    · apply (div_le_iff₀ nPos).2
      have up:=mul_le_mul_of_nonneg_right iMax (show 0≤(n:ℝ)^2*(L:ℝ)^11 by positivity)
      nlinarith only [ic,up]
    · apply (div_le_iff₀ mPos).2
      have up:=mul_le_mul_of_nonneg_right pMax (show 0≤(n:ℝ)*(m:ℝ)*(L:ℝ)^11 by positivity)
      nlinarith only [pc,up]
  have n2:(1:ℝ)≤(n:ℝ)^2:=one_le_pow₀ N
  have l11:(1:ℝ)≤(L:ℝ)^11:=one_le_pow₀ H
  have n2l:(1:ℝ)≤(n:ℝ)^2*(L:ℝ):=one_le_mul_of_one_le_of_one_le n2 H
  have energy:2*(n:ℝ)^2*(L:ℝ)+4≤6*(n:ℝ)^2*(L:ℝ):=by linarith
  have norm:0≤100*max I P*(n:ℝ)*(L:ℝ)^11:=by have :=hi.trans iMax;positivity
  have product:=mul_le_mul cap energy (show 0≤2*(n:ℝ)^2*(L:ℝ)+4 by positivity) norm
  have t:(1:ℝ)≤(n:ℝ)*(L:ℝ)^11:=one_le_mul_of_one_le_of_one_le N l11
  have down: (n:ℝ)^2*(L:ℝ) ≤ (n:ℝ)^3*(L:ℝ)^12:=by
    have h:=mul_le_mul_of_nonneg_left t (show 0≤(n:ℝ)^2*(L:ℝ) by positivity)
    nlinarith only [h]
  have sq:((n:ℝ)+1)^2≤4*(n:ℝ)^2:=by nlinarith only [N,mul_nonneg (sub_nonneg.mpr N) (sub_nonneg.mpr N)]
  have scaled:=mul_le_mul_of_nonneg_right sq lPos
  nlinarith only [product,bc,scaled,down,n2l]
end NLARootBatch.MixedReference
end
