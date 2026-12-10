module

public import SpectralRegularisation.Implementation.RootBatchMixedTargetOffPoleWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredScaledGainWork

@[expose] public section

/-! Combine the per-coordinate contributions of at most n nonempty
dyadic groups, then convert the componentwise bound to the Euclidean
accuracy used by the signed update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open scoped BigOperators

theorem sum_group_coordinates {n k : ℕ} (n1 : 1≤n) (ng : k≤n) (target actual : Fin k→ℂ)
    (err : ∀ j,‖actual j-target j‖≤1/(1000000*(n:ℝ)^4)) :
    ‖(∑ j,actual j)-(∑ j,target j)‖≤1/(1000000*(n:ℝ)^3) := by
  have np : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j,‖actual j-target j‖:=norm_sum_le _ _
    _ ≤ ∑ _ : Fin k,(1/(1000000*(n:ℝ)^4)):=Finset.sum_le_sum (fun j _=>err j)
    _ = (k:ℝ)*(1/(1000000*(n:ℝ)^4)):=by simp
    _ ≤ (n:ℝ)*(1/(1000000*(n:ℝ)^4)):=by gcongr
    _ = _:=by field_simp

theorem measured_l2_error {n : ℕ} (n1 : 1≤n) (actual target : EuclideanSpace ℂ (Fin n))
    (err : ∀ i,‖actual i-target i‖≤1/(1000000*(n:ℝ)^3)) :
    ‖actual-target‖≤1/(10000*(n:ℝ)^2) := by
  let e:=1/(1000000*(n:ℝ)^3)
  have np : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have ep : 0≤e:=by unfold e;positivity
  have nn : (1:ℝ)≤n:=by exact_mod_cast n1
  have total : ‖actual-target‖^2≤(n:ℝ)*e^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n,e^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (err i) 2)
      _ = (n:ℝ)*e^2:=by simp
  have val : ‖actual-target‖≤(n:ℝ)*e:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ _:=total
      _ ≤ (n:ℝ)^2*e^2:=mul_le_mul_of_nonneg_right (by nlinarith only [nn,sq_nonneg ((n:ℝ)-1)]) (sq_nonneg _)
      _ = _:=by ring
  apply val.trans
  unfold e
  field_simp
  nlinarith only [pow_nonneg np.le 3]
end NLARootBatch.Packed
end
