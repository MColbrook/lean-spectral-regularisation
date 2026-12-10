module

public import SpectralRegularisation.Implementation.RootAssemblyTerminalOutputFactorsWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator BigOperators

/-- Maximality of the actual dyadic radius bounds its terminal threshold.
The bound is valid even when the selector parameter exceeds one. -/
theorem threshold_from_maximal_radius (p:Parameters):
    Qterm p≤(2:ℝ)^33*(p.n:ℝ)*Real.sqrt p.L/p.delta:=by
  have hn:0<(p.n:ℝ):=by exact_mod_cast (show 0<p.n by have h:=p.order;omega)
  have hl:0<(p.L:ℝ):=by exact_mod_cast (show 0<p.L by have h:=p.level_positive;omega)
  have hm:(1:ℝ)≤(paperM p.n p.depth:ℝ):=by exact_mod_cast (paperM_bounds p).1
  have hr:=p.radius_positive
  have hd:=p.delta_positive
  have denom:0<(2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ):=by positivity
  have hnext:=(div_lt_iff₀ denom).mp p.radius_next
  have sq:p.delta^2≤((2:ℝ)^21*(p.n:ℝ)*Real.sqrt p.L*p.radius)^2:=by
    calc
      p.delta^2 ≤ p.delta^2*(paperM p.n p.depth:ℝ):=le_mul_of_one_le_right (sq_nonneg _) hm
      _ ≤ (2*p.radius)^2*((2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ)):=hnext.le
      _ = _:=by simp only [mul_pow,Real.sq_sqrt hl.le];ring
  have hlin: p.delta≤(2:ℝ)^21*(p.n:ℝ)*Real.sqrt p.L*p.radius:=
    (sq_le_sq₀ hd.le (by positivity)).mp sq
  unfold Qterm
  apply (div_le_div_iff₀ hr hd).mpr
  calc
    (2:ℝ)^12*p.delta ≤ (2:ℝ)^12*((2:ℝ)^21*(p.n:ℝ)*Real.sqrt p.L*p.radius):=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = _:=by ring

theorem explicit_terminal_factors {p:Parameters} {A:CMatrix p.n} {o:Output p.n} (h:TerminalFactors p A o):
    (∑ i,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖)≤
      (2:ℝ)^36*(p.n:ℝ)*Real.sqrt p.n*Real.sqrt p.L/p.delta ∧
    1/spectralGap (A+o.perturbation)≤(2:ℝ)^33*(p.n:ℝ)*Real.sqrt p.L/p.delta:=by
  have cap:=threshold_from_maximal_radius p
  refine ⟨h.projector_sum.trans ?_,h.inverse_spectral_gap.trans cap⟩
  calc
    8*Qterm p*Real.sqrt p.n ≤ 8*((2:ℝ)^33*(p.n:ℝ)*Real.sqrt p.L/p.delta)*Real.sqrt p.n:=by gcongr
    _ = _ :=by ring
end NLARootTerminalContinuation
end
