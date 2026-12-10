module

public import SpectralRegularisation.Implementation.RootBatchMeasuredOffPoleCellWork

@[expose] public section

/-! The squared distance test singles out at most one small denominator
per dyadic group. Charge the exact row only to that location. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open scoped BigOperators

def tinyPole {w : ℕ} (nodes : Fin w→ℂ) (z : ℂ) (T : ℝ) (i : Fin w) : Prop :=
  ‖z-nodes i‖<1/(4*T)

theorem tiny_unique {w : ℕ} (nodes : Fin w→ℂ) (z : ℂ) (T : ℝ) (tp : 0<T)
    (spacing : ∀ i j,i≠j → T⁻¹≤‖nodes i-nodes j‖) (i j : Fin w)
    (hi : tinyPole nodes z T i) (hj : tinyPole nodes z T j) : i=j := by
  by_contra ne
  have dist:=dist_triangle (nodes i) z (nodes j)
  rw [dist_comm (nodes i) z] at dist
  simp only [dist_eq_norm] at dist
  unfold tinyPole at hi hj
  have e : 1/(4*T)=T⁻¹/4:=by field_simp
  rw [e] at hi hj
  linarith only [spacing i j ne,hi,hj,dist,inv_pos.mpr tp]

theorem safe_reciprocal {w : ℕ} (nodes : Fin w→ℂ) (z : ℂ) (T : ℝ) (tp : 0<T)
    (i : Fin w) (far : ¬tinyPole nodes z T i) : ‖z-nodes i‖⁻¹≤4*T := by
  have p : 0<4*T:=by positivity
  have lower : 1/(4*T)≤‖z-nodes i‖:=le_of_not_gt far
  rw [one_div] at lower
  simpa only [inv_inv] using (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr p) lower) (inv_pos.mpr p)).2 lower

theorem tiny_group_clock {w : ℕ} (nodes : Fin w→ℂ) (z : ℂ) (T : ℝ) (tp : 0<T)
    (spacing : ∀ i j,i≠j → T⁻¹≤‖nodes i-nodes j‖) (work : Fin w→ℕ) (other exactCost : ℕ)
    (onNear : ∀ i,tinyPole nodes z T i → work i≤other+exactCost)
    (onFar : ∀ i,¬tinyPole nodes z T i → work i≤other) :
    (∑ i,work i)≤w*other+exactCost := by
  classical
  by_cases nonempty : ∃ j,tinyPole nodes z T j
  · obtain ⟨j,hj⟩:=nonempty
    have bound (i : Fin w) : work i≤other+(if i=j then exactCost else 0):=by
      by_cases ij : i=j
      · subst i;simpa using onNear j hj
      · have far : ¬tinyPole nodes z T i:=fun hi=>ij (tiny_unique nodes z T tp spacing i j hi hj)
        simpa [ij] using onFar i far
    calc
      _ ≤ ∑ i : Fin w,(other+(if i=j then exactCost else 0)):=Finset.sum_le_sum (fun i _=>bound i)
      _ = _:=by simp [Finset.sum_add_distrib]
  · push_neg at nonempty
    calc
      _ ≤ ∑ _i : Fin w,other:=Finset.sum_le_sum (fun i _=>onFar i (nonempty i))
      _ ≤ _:=by simp

end NLARootBatch.Packed
end
