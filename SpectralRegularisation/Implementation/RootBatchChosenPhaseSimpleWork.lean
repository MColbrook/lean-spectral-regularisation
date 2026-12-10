module

public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryRadiusWindowWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialGainBridgeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation Polynomial Complex Metric Real NLADegreeOneStationaryCount NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
/-- The weighted circle argument of phase_gain_from_mean only uses the nonzero
constant term to preserve simplicity at the actual selected point. -/
theorem selected_phase_nonsingular (p:Parameters)(B E F0:CMatrix p.n)(U V:Fin p.n→ℂ)(A:ℕ)(c0 z:ℂ)
    (nz:B.charpoly.discr≠0)(phase:PhaseChoice p ⟨B,E⟩ (outerProduct U V) F0 A c0 z):
    (B+((p.radius:ℂ)*z) • outerProduct U V).charpoly.discr≠0:=by
  let g := pencilDiscriminantPolynomial B U V
  let c := coefficient p E F0
  let a : ℂ := -(c/(p.radius:ℂ))
  let f : ℂ→ℂ := fun t=>Complex.exp (a*t)*g.eval t
  have hrR : p.radius≠0 := ne_of_gt p.radius_positive
  have hrC : (p.radius:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hrR
  have hExp (w : ℂ) : a*w=(-c)*(w/(p.radius:ℂ)) := by dsimp [a];ring
  have hFw (w : ℂ) : f w=(B+w • outerProduct U V).charpoly.discr*
      Complex.exp ((-c)*(w/(p.radius:ℂ))) := by
    change Complex.exp (a*w)*(pencilDiscriminantPolynomial B U V).eval w=_
    rw [hExp,pencilDiscriminantPolynomial_eval (by have:=p.order;omega : 1≤p.n)]
    ring
  have hSel : f ((p.radius:ℂ)*z)=(B+((p.radius:ℂ)*z) • outerProduct U V).charpoly.discr*
      Complex.exp ((-c)*z) := by
    rw [hFw,show ((p.radius:ℂ)*z)/(p.radius:ℂ)=z by field_simp]
  have hBound : ∀ w∈sphere 0 |p.radius|,(9/10:ℝ)*‖f w‖≤‖f ((p.radius:ℂ)*z)‖ := by
    intro w hw
    have hnorm : ‖w‖=p.radius := by
      simpa only [Metric.mem_sphere,dist_zero_right,abs_of_pos p.radius_positive] using hw
    have hunit : ‖w/(p.radius:ℂ)‖=1 := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive,hnorm,div_self hrR]
    have h:=phase.weighted (w/(p.radius:ℂ)) hunit
    rw [show (p.radius:ℂ)*(w/(p.radius:ℂ))=w by field_simp] at h
    change (9/10:ℝ)*‖(B+w • outerProduct U V).charpoly.discr*
      Complex.exp ((-c)*(w/(p.radius:ℂ)))‖≤
        ‖(B+((p.radius:ℂ)*z) • outerProduct U V).charpoly.discr*Complex.exp ((-c)*z)‖ at h
    rw [← hFw,← hSel] at h
    exact h
  have hg0 : g.eval 0≠0 := by
    dsimp only [g];rw [pencilDiscriminantPolynomial_eval_zero (by have:=p.order;omega : 1≤p.n)];exact nz
  have hWeighted := weighted_polynomial_log_bound g a ((p.radius:ℂ)*z) p.radius
    p.radius_positive hg0 hBound
  have hNe : f ((p.radius:ℂ)*z)≠0 := hWeighted.2
  rw [hSel] at hNe
  have hDisc : (B+((p.radius:ℂ)*z) • outerProduct U V).charpoly.discr≠0 :=
    (mul_ne_zero_iff.mp hNe).1
  exact hDisc
end NLARootBatch.Log.Pack
end
