module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialWeightedMeanWork

@[expose] public section

/-! Exact mean-versus-selected-weighted-value bound. Analytic maximum and
logarithm estimates allow zeros on the circle and maxima below one. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Polynomial Complex Metric MeromorphicOn Real
open scoped BigOperators Matrix.Norms.L2Operator

theorem weighted_polynomial_log_bound (g : Polynomial ℂ) (a target : ℂ) (R : ℝ)
    (hR : 0<R) (hg0 : g.eval 0≠0)
    (hBound : ∀ w∈sphere 0 |R|,(9/10:ℝ)*‖Complex.exp (a*w)*g.eval w‖≤
      ‖Complex.exp (a*target)*g.eval target‖) :
    circleAverage (fun w=>Real.log ‖g.eval w‖) 0 R-Real.log ‖g.eval 0‖≤
      Real.log ‖Complex.exp (a*target)*g.eval target‖-Real.log (9/10:ℝ)-Real.log ‖g.eval 0‖ ∧
      Complex.exp (a*target)*g.eval target≠0 := by
  let f : ℂ→ℂ := fun w=>Complex.exp (a*w)*g.eval w
  have hf : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by
    intro w hw
    exact (show AnalyticAt ℂ (fun t=>Complex.exp (a*t)) w by fun_prop).mul
      ((AnalyticOnNhd.eval_polynomial g) w (Set.mem_univ w))
  have hf0 : f 0≠0 := by simpa [f] using hg0
  obtain ⟨w,hw,hpos,hmax⟩ := NLAJensenMaximum.exists_circle_modulus_max f 0 R hR hf hf0
  have hSelected : 0<‖f target‖ := by
    have h:=hBound w hw
    change (9/10:ℝ)*‖f w‖≤‖f target‖ at h
    nlinarith
  let b : ℝ := ‖f target‖/(9/10:ℝ)
  have hb : 0<b := div_pos hSelected (by norm_num)
  have hbound : ∀ w∈sphere 0 |R|,‖f w‖≤b := by
    intro w hw
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<9/10)).2
    have h:=hBound w hw
    change (9/10:ℝ)*‖f w‖≤‖f target‖ at h
    nlinarith
  have hMean := NLAJensenMaximum.meanGrowth_le_log_bound_ratio f 0 R b hR hb hf hf0 hbound
  dsimp only [f] at hMean
  rw [polynomial_exp_circle_mean g a R hR hg0] at hMean
  simp only [mul_zero,Complex.exp_zero,one_mul] at hMean
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt (norm_pos_iff.mpr hg0))] at hMean
  change _≤Real.log (‖f target‖/(9/10:ℝ))-Real.log ‖g.eval 0‖ at hMean
  rw [Real.log_div (ne_of_gt hSelected) (by norm_num : (9/10:ℝ)≠0)] at hMean
  exact ⟨hMean,norm_pos_iff.mp hSelected⟩

end NLARootLocalStagePotential
end
