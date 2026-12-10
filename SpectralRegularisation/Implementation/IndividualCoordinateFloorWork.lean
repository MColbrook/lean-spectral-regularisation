module

public import SpectralRegularisation

@[expose] public section

/-! Exact paper coordinate threshold and its field-computable normSq
clamp. Equality at the threshold is preserved by the strict comparison. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateAdjustment
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def euclidean {n : ℕ} (v : Fin n → ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 v

def threshold {n : ℕ} (X Y : CMatrix n) : ℝ :=
  1/(100*(n:ℝ)^3*(1+frobeniusSquared X+frobeniusSquared Y))

def coordinateFloor (theta : ℝ) (z : ℂ) : ℂ :=
  if Complex.normSq z < theta^2 then (theta:ℂ) else z

def adjustedColumn {n : ℕ} (X Y : CMatrix n) (u : Fin n → ℂ) : Fin n → ℂ :=
  X.mulVec (fun i=>coordinateFloor (threshold X Y) (Y.mulVec u i))

def adjustedRow {n : ℕ} (X Y : CMatrix n) (v : Fin n → ℂ) : Fin n → ℂ :=
  Matrix.vecMul (fun i=>coordinateFloor (threshold X Y) (Matrix.vecMul v X i)) Y

def rowOverlap {n : ℕ} (P : CMatrix n) (u v : Fin n → ℂ) : ℂ :=
  ∑ i,∑ j,v i*P i j*u j

theorem threshold_positive {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n) :
    0 < threshold X Y := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hX:=frobeniusSquared_nonneg X
  have hY:=frobeniusSquared_nonneg Y
  unfold threshold
  positivity

theorem coordinateFloor_properties (theta : ℝ) (ht : 0 < theta) (z : ℂ) :
    theta ≤ ‖coordinateFloor theta z‖ ∧ coordinateFloor theta z≠0 ∧
      ‖coordinateFloor theta z-z‖ ≤ 2*theta ∧
      (theta ≤ ‖z‖ → coordinateFloor theta z=z) := by
  have hTheta : ‖(theta:ℂ)‖=theta := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  by_cases hSmall : Complex.normSq z < theta^2
  · have hz : ‖z‖ < theta := by
      apply (sq_lt_sq₀ (norm_nonneg _) ht.le).mp
      simpa only [Complex.normSq_eq_norm_sq] using hSmall
    rw [coordinateFloor,if_pos hSmall]
    refine ⟨by rw [hTheta],?_,?_,?_⟩
    · exact norm_pos_iff.mp (by rw [hTheta];exact ht)
    · exact (norm_sub_le _ _).trans (by rw [hTheta];linarith only [hz])
    · intro hh
      exact False.elim (not_le_of_gt hz hh)
  · have hz : theta ≤ ‖z‖ := by
      apply (sq_le_sq₀ ht.le (norm_nonneg _)).mp
      simpa only [Complex.normSq_eq_norm_sq] using not_lt.mp hSmall
    rw [coordinateFloor,if_neg hSmall]
    exact ⟨hz,norm_pos_iff.mp (lt_of_lt_of_le ht hz),by simpa only [sub_self,norm_zero] using (by positivity : (0:ℝ) ≤ 2*theta),fun _=>rfl⟩

end NLAIndividualCoordinateAdjustment
end
