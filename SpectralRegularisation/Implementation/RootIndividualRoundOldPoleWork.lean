module

public import SpectralRegularisation.Implementation.RootIndividualRoundSpectralGapWork
public import SpectralRegularisation.Implementation.RootRepeatedReferenceGapWork
public import SpectralRegularisation.Implementation.RootSecondIndividualTrialGainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
/-! The argument from RootSecondIndividualOldValueLowerWork applied to the arrays and fitted directions of an arbitrary observed round. -/
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem round_old_value_lower {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState}
    {round : ℕ} {y : ℂ} {k Ab : ℕ} (h : RoundObservation p A base round b r f) (frame : Frame b f)
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let th:=threshold (physicalX p.n b) (physicalW p.n b)
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    ∀ i : Fin p.n,p.radius*th^2*(((2:ℝ)^oldGapExponent p)⁻¹)^(p.n-1)≤
      ‖(phasePoint p x F F y).B.charpoly.eval (physicalValues p.n b i)‖ :=by
  intro F x th phase i
  let ref := h
  let X:=physicalX p.n b
  let W:=physicalW p.n b
  let u0:=readVector p.n g.memory (g.indices 110010)
  let v0:=readVector p.n g.memory (g.indices 110011)
  let u:=readVector p.n g.memory (g.indices 110014)
  let row:=readVector p.n g.memory (g.indices 110015)
  have nd:=(frame.ports 0 (by decide)).trans ref.dimension
  have cert:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res wt
  have ht:=threshold_positive (lt_of_lt_of_le (by decide : 0<2) p.order) X W
  obtain ⟨uc,vc⟩:=adjusted_reference_coordinates X W ref.right_inverse ref.left_inverse u0 v0
  have ul : th≤‖W.mulVec u i‖:=by
    rw [show u=adjustedColumn X W u0 from cert.left_formula,uc]
    exact (coordinateFloor_properties _ ht _).1
  have vl : th≤‖vecMul row X i‖:=by
    rw [show row=adjustedRow X W v0 from cert.right_formula,vc]
    exact (coordinateFloor_properties _ ht _).1
  have tl : p.radius≤‖(p.radius:ℂ)*y‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    exact le_mul_of_one_le_right p.radius_positive.le phase.radius.1
  have der:=round_derivative_scale h i
  change _≤‖(physicalB p.n b+((p.radius:ℂ)*y) • rowOuter u row).charpoly.eval _‖
  rw [NLARootFirstIndividualUpdate.old_value_norm _ X W _ u row ref.left_inverse ref.right_inverse ref.diagonalization,pow_two]
  exact mul_le_mul (mul_le_mul tl (mul_le_mul vl ul ht.le (norm_nonneg _)) (mul_nonneg ht.le ht.le) (norm_nonneg _))
    der (by positivity) (by positivity)
end NLARootIndividualReference
end
