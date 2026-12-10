module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

/-! Scalar estimates for the manuscript's fast batch flag count.
The three relative norm and pairing comparisons are the windows used in
RootBatchPhysicalRatioWork. The fourth comparison includes the conversion
from Euclidean distance to the computed taxicab distance. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch

theorem taxicab_gap_quarter_window {g e d : ℝ} (gpos : 0 < g) (nonneg : 0 ≤ d)
    (elo : 3*g/4 ≤ e) (ehi : e ≤ 5*g/4) (lower : e^2 ≤ d^2) (upper : d^2 ≤ 2*e^2) :
    3*g/4 ≤ d ∧ d ≤ (10/7)*(5*g/4) := by
  have ep : 0 < e := by linarith
  have base : e ≤ d := (sq_le_sq₀ ep.le nonneg).mp lower
  have ratio : d ≤ (10/7)*e := by
    apply (sq_le_sq₀ nonneg (by positivity)).mp
    nlinarith only [upper, sq_nonneg e]
  exact ⟨elo.trans base, ratio.trans (mul_le_mul_of_nonneg_left ehi (by norm_num))⟩

theorem taxicab_ratio_four {x y p g X Y P G : ℝ}
    (xp : 0 < x) (yp : 0 < y) (pp : 0 < p) (gp : 0 < g)
    (xl : 3*x/4 ≤ X) (xu : X ≤ 5*x/4) (yl : 3*y/4 ≤ Y) (yu : Y ≤ 5*y/4)
    (pl : 3*p/4 ≤ P) (pu : P ≤ 5*p/4) (gl : 3*g/4 ≤ G) (gu : G ≤ (10/7)*(5*g/4)) :
    (x*y/(p*g))/4 ≤ X*Y/(P*G) ∧ X*Y/(P*G) ≤ 4*(x*y/(p*g)) := by
  have Xp : 0 < X := by linarith
  have Yp : 0 < Y := by linarith
  have Pp : 0 < P := by linarith
  have Gp : 0 < G := by linarith
  have base : 0 < p*g := mul_pos pp gp
  have obs : 0 < P*G := mul_pos Pp Gp
  have numLo := mul_le_mul xl yl (by positivity) Xp.le
  have numHi := mul_le_mul xu yu Yp.le (by positivity)
  have denLo := mul_le_mul pl gl (by positivity) Pp.le
  have denHi := mul_le_mul pu gu Gp.le (by positivity)
  have nl := mul_le_mul_of_nonneg_right numLo base.le
  have nu := mul_le_mul_of_nonneg_right numHi base.le
  have dl := mul_le_mul_of_nonneg_left denLo (mul_pos xp yp).le
  have du := mul_le_mul_of_nonneg_left denHi (mul_pos xp yp).le
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) obs]
    nlinarith only [nl, du, (mul_pos (mul_pos xp yp) base).le]
  · rw [← mul_div_assoc, div_le_div_iff₀ obs base]
    nlinarith only [nu, dl, (mul_pos (mul_pos xp yp) base).le]

end NLARootBatch
end
