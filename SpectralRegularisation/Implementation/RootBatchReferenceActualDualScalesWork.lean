module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecision
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootTerminalContinuation NLAMatrixVectorNormBridge NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

def colLength {n : ℕ} (X : CMatrix n) (i : Fin n) : ℝ :=
  ‖(toLp 2 (fun j => X j i) : EuclideanSpace ℂ (Fin n))‖

def rowLength {n : ℕ} (W : CMatrix n) (i : Fin n) : ℝ :=
  ‖(toLp 2 (fun j => W i j) : EuclideanSpace ℂ (Fin n))‖

theorem projector_lengths {n : ℕ} (X W : CMatrix n) (i : Fin n) :
    ‖basisProjector X W i‖ = rowLength W i * colLength X i := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [basisProjector_square_norm,rowLength,colLength,mul_pow,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp]
  ring

theorem dyadic_scale_window (y : ℝ) (hy : 1≤y) :
    y ≤ (2:ℝ)^NLARootRealDyadicCount.ceiling y ∧
      (2:ℝ)^NLARootRealDyadicCount.ceiling y ≤ 2*y := by
  refine ⟨NLARootRealDyadicCount.ceiling_spec y,?_⟩
  cases h : NLARootRealDyadicCount.ceiling y with
  | zero => simp;linarith
  | succ k =>
    have small:=NLARootRealDyadicCount.ceiling_min y k (by omega)
    rw [pow_succ]
    linarith

/-- The right dual is the stored W row. For the left reference use Wᴴ
times the reciprocal of the first dyadic upper bound for the row length.
Its dual has length that dyadic bound times the stored X column length. -/
theorem actual_dual_scales {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready f : MachineState} (obs : RoundObservation p A base k b ready f) (i : Fin p.n) :
    let X := physicalX p.n b
    let W := physicalW p.n b
    let x := colLength X i
    let w := rowLength W i
    let P := ‖basisProjector X W i‖
    let a := (2:ℝ)^NLARootRealDyadicCount.ceiling w
    (1/2:ℝ)≤x ∧ x≤1 ∧ (1/2:ℝ)≤w/a ∧ w/a≤1 ∧ w≤2*P ∧ a*x≤2*P := by
  intro X W x w P a
  have id : P=w*x := projector_lengths X W i
  have col : ‖columnMatrix X i‖=x := by
    simpa only [x,colLength,columnMatrix] using column_operator_norm_eq_euclidean (columnMatrix X i)
  have bounds:=obs.normalized.columns i
  change (8/9:ℝ)≤‖columnMatrix X i‖ ∧ ‖columnMatrix X i‖≤1 at bounds
  rw [col] at bounds
  have xpos : 0≤x := by dsimp [x,colLength];positivity
  have wpos : 0≤w := by dsimp [w,rowLength];positivity
  have p1 : 1≤P := one_le_basisProjector_norm X W obs.left_inverse i
  have w1 : 1≤w := by nlinarith only [p1,id,mul_le_mul_of_nonneg_left bounds.2 wpos]
  have ab := dyadic_scale_window w w1
  have apos : 0 < a := by dsimp [a];positivity
  have half : 1/2 ≤ w/a := (le_div_iff₀ apos).2 (by change (1/2:ℝ)*a≤w;linarith only [ab.2])
  have wcap : w ≤ 2*P := by nlinarith only [mul_le_mul_of_nonneg_right bounds.1 wpos,wpos,id]
  have acap : a*x ≤ 2*P := by nlinarith only [mul_le_mul_of_nonneg_right ab.2 xpos,id]
  exact ⟨by linarith only [bounds.1],bounds.2,half,(div_le_one apos).2 ab.1,wcap,acap⟩

end NLARootBatch.ReferencePrecision
end
