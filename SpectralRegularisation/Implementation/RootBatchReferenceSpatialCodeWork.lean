module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

def spatialCode (h:ℕ) (I:GridKey):ℤ:=(4:ℤ)^h+cellCode h I

theorem spatial_code_bounds {h:ℕ} {I:GridKey} (inside:inGrid h I):
    (4:ℤ)^h≤spatialCode h I ∧ spatialCode h I<2*(4:ℤ)^h:=by
  let B:ℤ:=2^h
  have bp:0<B:=by dsimp [B];positivity
  have eq:(4:ℤ)^h=B*B:=by dsimp [B];rw [←mul_pow];norm_num
  obtain ⟨lo,hi,bot,top⟩:=inside
  change I.1<B at hi;change I.2<B at top
  unfold spatialCode cellCode
  change 4^h≤4^h+(I.1*B+I.2) ∧ 4^h+(I.1*B+I.2)<2*(4:ℤ)^h
  rw [eq]
  have mono:=mul_le_mul_of_nonneg_right (show I.1+1≤B by omega) bp.le
  constructor
  · nlinarith [mul_nonneg lo bp.le]
  · nlinarith

theorem spatial_codes_strict_levels {h k:ℕ} {I J:GridKey} (early:h<k) (inside:inGrid h I) (later:inGrid k J):
    spatialCode h I < spatialCode k J:=by
  have step:(4:ℤ)^(h+1)≤4^k:=pow_le_pow_right₀ (by norm_num) early
  rw [pow_succ] at step
  have lo:0<(4:ℤ)^h:=by positivity
  grind [spatial_code_bounds inside,spatial_code_bounds later] 

theorem spatial_code_iff {h k:ℕ} {I J:GridKey} (ii:inGrid h I) (jj:inGrid k J):
    spatialCode h I=spatialCode k J ↔ h=k ∧ I=J:=by
  constructor
  · intro eq
    have hk:h=k:=by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact (spatial_codes_strict_levels lt ii jj).ne eq
      · exact (spatial_codes_strict_levels gt jj ii).ne eq.symm
    subst k
    exact ⟨rfl,cell_code_injective ii jj (Int.add_left_cancel eq)⟩
  · rintro ⟨rfl,rfl⟩;rfl

/-- A single lexicographically ordered three-word record array can store all
levels without collisions. The key is an integer and needs no bit-length-sized array. -/
theorem original_cell_index_eq {h k:ℕ} (x z:ℂ) (xr:‖x‖≤2) (zr:‖z‖≤2):
    spatialCode h (sourceKey (cellWidth h) x)=spatialCode k (sourceKey (cellWidth k) z) ↔
      h=k ∧ sourceKey (cellWidth h) x=sourceKey (cellWidth k) z:=
  spatial_code_iff (source_key_in_grid h x xr) (source_key_in_grid k z zr)
end NLARootBatch.MomentGeometry
end
