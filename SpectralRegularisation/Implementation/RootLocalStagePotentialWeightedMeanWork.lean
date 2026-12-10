module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Multiplication by an everywhere nonzero analytic exponential preserves
the Jensen divisor and hence the circle logarithmic mean. This reuses the
attributed Mathlib/JensenBounds divisor formula rather than identifying
logarithms pointwise at a possible boundary zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Polynomial Complex Metric MeromorphicOn Real
open scoped BigOperators Matrix.Norms.L2Operator

theorem polynomial_exp_divisor (g : Polynomial ℂ) (a : ℂ) (R : ℝ) :
    divisor (fun z=>Complex.exp (a*z)*g.eval z) (closedBall 0 |R|)=
      divisor (fun z=>g.eval z) (closedBall 0 |R|) := by
  have hg : AnalyticOnNhd ℂ (fun z=>g.eval z) (closedBall 0 |R|) := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial g) z (Set.mem_univ z))
  have hw : AnalyticOnNhd ℂ (fun z=>Complex.exp (a*z)*g.eval z) (closedBall 0 |R|) := by
    intro z hz
    exact (show AnalyticAt ℂ (fun w=>Complex.exp (a*w)) z by fun_prop).mul ((AnalyticOnNhd.eval_polynomial g) z (Set.mem_univ z))
  ext z
  by_cases hz : z∈closedBall 0 |R|
  · rw [hw.meromorphicOn.divisor_apply hz,hg.meromorphicOn.divisor_apply hz]
    have he : AnalyticAt ℂ (fun w=>Complex.exp (a*w)) z := by fun_prop
    have h := meromorphicOrderAt_mul_of_ne_zero (f:=fun w=>g.eval w) he (Complex.exp_ne_zero _)
    exact congrArg (fun q : WithTop ℤ=>q.untop₀) h
  · simp only [MeromorphicOn.divisor_def,hz,and_false,ite_false]

theorem polynomial_exp_circle_mean (g : Polynomial ℂ) (a : ℂ) (R : ℝ)
    (hR : 0<R) (hg0 : g.eval 0≠0) :
    circleAverage (fun z=>Real.log ‖Complex.exp (a*z)*g.eval z‖) 0 R=
      circleAverage (fun z=>Real.log ‖g.eval z‖) 0 R := by
  have hg : AnalyticOnNhd ℂ (fun z=>g.eval z) (closedBall 0 |R|) := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial g) z (Set.mem_univ z))
  have hw : AnalyticOnNhd ℂ (fun z=>Complex.exp (a*z)*g.eval z) (closedBall 0 |R|) := by
    intro z hz
    exact (show AnalyticAt ℂ (fun w=>Complex.exp (a*w)) z by fun_prop).mul ((AnalyticOnNhd.eval_polynomial g) z (Set.mem_univ z))
  have hw0 : (fun z=>Complex.exp (a*z)*g.eval z) 0≠0 := by simpa using hg0
  have h := NLAJensenBounds.logarithmicMeanGrowth_eq_divisor
    (fun z=>Complex.exp (a*z)*g.eval z) 0 R hR hw hw0
  have h' := NLAJensenBounds.logarithmicMeanGrowth_eq_divisor (fun z=>g.eval z) 0 R hR hg hg0
  rw [polynomial_exp_divisor] at h
  unfold NLAJensenBounds.logarithmicMeanGrowth at h h'
  simp only [mul_zero,Complex.exp_zero,one_mul] at h
  linarith

end NLARootLocalStagePotential
end
