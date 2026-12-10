module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedFeaturesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeatureBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

theorem padded_feature_size (n r s τ:ℕ) (dim:r≤n) (n1:1≤n):
    Fintype.card (FeatureIndex (τ+14) r s)≤2^14*n*(s+1)*(τ+14+1):=by
  rw [padded_feature_count]
  have a:=Nat.mul_le_mul_right s dim
  have b:=Nat.mul_le_mul_left 1681 a
  have c:=Nat.mul_le_mul_left (τ+14+1) b
  have pos:1≤n*(s+1)*(τ+14+1):=by
    have h:0<n*(s+1)*(τ+14+1):=by positivity
    omega
  have scale:n*s≤n*(s+1):=by gcongr <;> omega
  calc
    _≤1+(τ+14+1)*(1681*(n*s)):=by omega
    _≤1+1681*(n*(s+1)*(τ+14+1)):=by
      rw [show 1681*(n*(s+1)*(τ+14+1))=(τ+14+1)*(1681*(n*(s+1))) by ring]
      gcongr
    _≤2^14*n*(s+1)*(τ+14+1):=by
      rw [show 2^14*n*(s+1)*(τ+14+1)=16384*(n*(s+1)*(τ+14+1)) by ring]
      omega

theorem feature_vector_bound {d r s τ:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (z:ℂ)
    (entry:∀ i a,‖U i a‖≤2) (f:FeatureIndex (τ+14) r s) (i:Fin d):
    ‖featureVector x U z f i‖≤2:=by
  classical
  rcases f with u|⟨h,v,a,j⟩
  · simp [featureVector];split_ifs <;> norm_num
  · dsimp only [featureVector]
    split_ifs
    · exact bounded_feature_entry x U _ _ a j.val i (entry i a)
    · simp

theorem feature_weight_bound {n d r s τ:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ)
    (P:ℝ) (pos:0≤P) (n1:1≤n) (sep:∀ a b:Fin d,a≠b → ((2:ℝ)^τ)⁻¹≤‖x a-x b‖)
    (coef:∀ a,‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P)
    (low:∀ i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (f:FeatureIndex (τ+14) r s):‖featureWeight x U c z f‖≤(2:ℝ)^(2*τ+16)*n*P:=by
  classical
  rcases f with u|⟨h,v,a,j⟩
  · let S:=unresolvedIndices x z (τ+14)
    change ‖∑ i∈S,lowCoordinate x U c z i‖≤_
    by_cases occupied:S.Nonempty
    · obtain ⟨i,hi⟩:=occupied
      have member(k:Fin d):k∈S ↔ firstFar z (x k) (τ+14)=none:=by simp [S,unresolvedIndices]
      rw [Finset.sum_eq_single i]
      · have pw:(2:ℝ)^τ≤2^(2*τ+16):=pow_le_pow_right₀ (by norm_num) (by omega)
        have nn:(1:ℝ)≤n:=by exact_mod_cast n1
        have up:=mul_le_mul pw nn (by norm_num) (by positivity)
        apply (low i).trans
        exact mul_le_mul_of_nonneg_right (by simpa using up) pos
      · intro k hk ne;exact False.elim (ne (unresolved_unique x z sep ((member k).1 hk) ((member i).1 hi)))
      · exact fun bad=>False.elim (bad hi)
    · rw [Finset.not_nonempty_iff_eq_empty.mp occupied];simp;positivity
  · let I:=offsetCell 20 (sourceKey (cellWidth h.val) z) v
    change ‖if I∈acceptedKeys x z (τ+14) h.val then cellCoefficient c z h.val I a j.val else 0‖≤_
    split_ifs with hit
    · obtain ⟨i,ii,eq⟩:=Finset.mem_image.mp hit
      have far:8*cellWidth h.val < ‖z-cellCenter (cellWidth h.val) I‖:=by
        rw [←eq]
        exact (first_far_some (Finset.mem_filter.mp ii).2).2.1
      exact far_coefficient_bound c z I a j.val P pos n1 (by omega) (coef a) far
    · simp;positivity
end NLARootBatch.MomentGeometry
end
