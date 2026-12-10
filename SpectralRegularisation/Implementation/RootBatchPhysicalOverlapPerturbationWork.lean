module

public import SpectralRegularisation.Implementation.RootBatchPhysicalProjectorSetWork

@[expose] public section

/-! Stability of the selected overlap when the physical nominal signs
are replaced by their approximate applications of the reference basis. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

def evaluation {n : ℕ} (P : CMatrix n) (u v : EuclideanSpace ℂ (Fin n)) :=
  projectorOverlap P (fun j=>u j) (fun j=>v j)

theorem evaluation_inner {n : ℕ} (P : CMatrix n) (u v : EuclideanSpace ℂ (Fin n)) :
    evaluation P u v=inner ℂ v (toLp 2 (P *ᵥ (fun j=>u j)) : EuclideanSpace ℂ (Fin n)) := by
  simp only [evaluation,projectorOverlap,PiLp.inner_apply,RCLike.inner_apply,
    PiLp.toLp_apply,Matrix.mulVec,dotProduct,starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evaluation_norm {n : ℕ} (P : CMatrix n) (u v : EuclideanSpace ℂ (Fin n)) :
    ‖evaluation P u v‖≤‖P‖*(‖u‖*‖v‖) := by
  rw [evaluation_inner]
  have hv:=norm_inner_le_norm (𝕜:=ℂ) v (toLp 2 (P *ᵥ (fun j=>u j)) : EuclideanSpace ℂ (Fin n))
  calc
    _ ≤ _ := hv
    _ ≤ ‖v‖*(‖P‖*‖u‖):=mul_le_mul_of_nonneg_left (P.l2_opNorm_mulVec u) (norm_nonneg v)
    _ = _ := by ring

theorem evaluation_sub {n : ℕ} (P : CMatrix n) (u v u0 v0 : EuclideanSpace ℂ (Fin n)) :
    evaluation P u0 v0-evaluation P u v=evaluation P (u0-u) v0+evaluation P u (v0-v) := by
  simp only [evaluation,projectorOverlap,PiLp.sub_apply,star_sub]
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evaluation_distance {n : ℕ} (P : CMatrix n) (u v u0 v0 : EuclideanSpace ℂ (Fin n))
    (ε : ℝ) (left : ‖u0-u‖≤ε) (right : ‖v0-v‖≤ε) (un : ‖u‖≤1) (vn : ‖v0‖≤1) :
    ‖evaluation P u0 v0-evaluation P u v‖≤‖P‖*(2*ε) := by
  rw [evaluation_sub]
  have en:=(norm_nonneg _).trans left
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖P‖*(‖u0-u‖*‖v0‖)+‖P‖*(‖u‖*‖v0-v‖) := add_le_add (evaluation_norm ..) (evaluation_norm ..)
    _ ≤ ‖P‖*(ε*1)+‖P‖*(1*ε) := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul left vn (norm_nonneg _) en) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul un right (norm_nonneg _) (by norm_num)) (norm_nonneg _))
    _ = _ := by ring

theorem evaluation_margin {n : ℕ} (hn : 1≤n) (P : CMatrix n) (u v u0 v0 : EuclideanSpace ℂ (Fin n))
    (ε : ℝ) (left : ‖u0-u‖≤ε) (right : ‖v0-v‖≤ε) (un : ‖u‖≤1) (vn : ‖v0‖≤1)
    (tiny : ε≤1/((2:ℝ)^13*n)) (mark : ‖P‖/((2:ℝ)^10*n)≤‖evaluation P u0 v0‖) :
    ‖P‖/((2:ℝ)^13*n)≤‖evaluation P u v‖ := by
  have npos : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have diff:=(norm_sub_norm_le (evaluation P u0 v0) (evaluation P u v)).trans
    (evaluation_distance P u v u0 v0 ε left right un vn)
  have small:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tiny (by norm_num : (0:ℝ)≤2)) (norm_nonneg P)
  have alg : ‖P‖/((2:ℝ)^10*n)=8*(‖P‖/((2:ℝ)^13*n)) := by ring
  have alg' : ‖P‖*(2*(1/((2:ℝ)^13*n)))=2*(‖P‖/((2:ℝ)^13*n)) := by ring
  rw [alg'] at small
  rw [alg] at mark
  linarith [show 0≤‖P‖/((2:ℝ)^13*n) by positivity]

end NLARootBatch.Gather
end
