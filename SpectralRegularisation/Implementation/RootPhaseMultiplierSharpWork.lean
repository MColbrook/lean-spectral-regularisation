module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential

/-- The multiplier estimate in the manuscript follows from the actual
feasibility inequality for the selected dyadic radius. -/
theorem phase_multiplier_sharp (p : Parameters) :
    2*nu p*p.radius*p.delta ≤ 32*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
  have hn : (0:ℝ)<p.n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) p.order)
  have hL : (0:ℝ)<p.L := by exact_mod_cast p.level_positive
  have hd:=p.delta_positive
  have hr:=p.radius_positive
  have cross := (le_div_iff₀ (by positivity : 0<(2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ))).mp p.radius_feasible
  have bound : (2:ℝ)^20*(p.n:ℝ)*(p.L:ℝ)*p.radius ≤
      p.delta*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow p.delta,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right cross hL.le]
  calc
    2*nu p*p.radius*p.delta = (32*(p.n:ℝ)/p.delta)*((2:ℝ)^20*(p.n:ℝ)*(p.L:ℝ)*p.radius) := by
      unfold nu
      field_simp [hd.ne'] <;> ring
    _ ≤ (32*(p.n:ℝ)/p.delta)*(p.delta*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ))) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by field_simp [hd.ne']

end NLARootLocalStagePotential
end
