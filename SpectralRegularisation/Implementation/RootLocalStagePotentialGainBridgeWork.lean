module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialWeightedBoundWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogNumericsWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialAlgebraWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialPencilWork

@[expose] public section

/-! Convert the existing true weighted-phase postcondition into a gain
bound with the actual unweighted pencil mean. No gain witness is an input.
The exponential mean equality treats boundary zeros via the Jensen divisor. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Polynomial Complex Metric Real
  NLADegreeOneStationaryCount
open scoped BigOperators Matrix.Norms.L2Operator

theorem phase_gain_from_mean (p : Parameters) (D : SimpleMatrixPencil p.n)
    (E F0 : CMatrix p.n) (A : ℕ) (c0 z : ℂ)
    (phase : PhaseChoice p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 A c0 z)
    (hNominal : frobeniusSquared F0≤1) :
    (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 z).B.charpoly.discr≠0 ∧
    circleAverage (fun t=>Real.log ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval t‖)
      0 p.radius-Real.log ‖D.B.charpoly.discr‖+Real.log (9/10:ℝ)-
        (paperM p.n p.depth:ℝ)/(2:ℝ)^15 ≤
      potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 z)-potential p ⟨D.B,E⟩ := by
  let g := pencilDiscriminantPolynomial D.B D.u D.v
  let c := coefficient p E F0
  let a : ℂ := -(c/(p.radius:ℂ))
  let f : ℂ→ℂ := fun t=>Complex.exp (a*t)*g.eval t
  have hrR : p.radius≠0 := ne_of_gt p.radius_positive
  have hrC : (p.radius:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hrR
  have hExp (w : ℂ) : a*w=(-c)*(w/(p.radius:ℂ)) := by dsimp [a];ring
  have hFw (w : ℂ) : f w=(D.B+w • outerProduct D.u D.v).charpoly.discr*
      Complex.exp ((-c)*(w/(p.radius:ℂ))) := by
    change Complex.exp (a*w)*(pencilDiscriminantPolynomial D.B D.u D.v).eval w=_
    rw [hExp,pencilDiscriminantPolynomial_eval (by have:=p.order;omega : 1≤p.n)]
    ring
  have hSel : f ((p.radius:ℂ)*z)=(D.B+((p.radius:ℂ)*z) • outerProduct D.u D.v).charpoly.discr*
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
    change (9/10:ℝ)*‖(D.B+w • outerProduct D.u D.v).charpoly.discr*
      Complex.exp ((-c)*(w/(p.radius:ℂ)))‖≤
        ‖(D.B+((p.radius:ℂ)*z) • outerProduct D.u D.v).charpoly.discr*Complex.exp ((-c)*z)‖ at h
    rw [← hFw,← hSel] at h
    exact h
  have hg0 := pencil_nonzero_at_zero p D
  have hWeighted := weighted_polynomial_log_bound g a ((p.radius:ℂ)*z) p.radius
    p.radius_positive hg0 hBound
  have hNe : f ((p.radius:ℂ)*z)≠0 := hWeighted.2
  rw [hSel] at hNe
  have hDisc : (D.B+((p.radius:ℂ)*z) • outerProduct D.u D.v).charpoly.discr≠0 :=
    (mul_ne_zero_iff.mp hNe).1
  have hlog : Real.log ‖f ((p.radius:ℂ)*z)‖=
      Real.log ‖(D.B+((p.radius:ℂ)*z) • outerProduct D.u D.v).charpoly.discr‖-(c*z).re := by
    rw [hSel,norm_mul,Real.log_mul (ne_of_gt (norm_pos_iff.mpr hDisc))
      (ne_of_gt (norm_pos_iff.mpr (Complex.exp_ne_zero _))),Complex.norm_exp,Real.log_exp]
    rw [neg_mul,Complex.neg_re]
    ring
  have hMean := hWeighted.1
  change circleAverage (fun t=>Real.log ‖g.eval t‖) 0 p.radius-Real.log ‖g.eval 0‖≤
    Real.log ‖f ((p.radius:ℂ)*z)‖-Real.log (9/10:ℝ)-Real.log ‖g.eval 0‖ at hMean
  rw [hlog] at hMean
  dsimp only [g] at hMean
  rw [pencilDiscriminantPolynomial_eval_zero (by have:=p.order;omega : 1≤p.n)] at hMean
  have hIdentity := phase_identity p (⟨D.B,E⟩:Point p.n) (outerProduct D.u D.v) F0 z
  have hPenalty := phase_penalty_bound p (⟨D.B,E⟩:Point p.n) (outerProduct D.u D.v) F0 A c0 z phase hNominal
  change potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 z)-potential p ⟨D.B,E⟩=
    Real.log ‖(D.B+((p.radius:ℂ)*z) • outerProduct D.u D.v).charpoly.discr‖-
      Real.log ‖D.B.charpoly.discr‖-(c*z).re-
      nu p*p.radius^2*‖z‖^2*frobeniusSquared F0 at hIdentity
  exact ⟨hDisc,by linarith⟩

end NLARootLocalStagePotential
end
