module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentSpectralBoundsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentBasisWork
public import SpectralRegularisation.Implementation.RootTerminalPhysicalGainWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPoleDistanceWork

@[expose] public section

/-! The terminal coordinates use the same floor as the individual step.
The old-pole norm identity and dyadic conversion are reused from
RootFirstIndividualPoleLowerWork and RootFirstIndividualPoleDistanceWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalPhase
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLiteralFirstSelection
  NLARootLocalStagePotential NLAIndividualCoordinateAdjustment NLARootFirstIndividualGain
  NLARootFirstIndividualUpdate NLARootTerminalExecution NLARootOldPoleEnvelopeAlgebra
  NLARootOldPoleReferenceDistance NLARootOldPoleRadiusDyadic NLARootSeedTriangularSubstitutionDyadic
open scoped Matrix.Norms.L2Operator BigOperators

open NLARootTerminalContinuation NLARootInstalledArrayViews
theorem recurrent_old_eval (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (ref : TerminalBasis p.n s) (d : Directions p.n s f i) {gap : ℝ} (hg : 0≤gap)
    (nodeGap : ∀ a b,a≠b → gap≤‖nodes p.n s a-nodes p.n s b‖)
    {z : ℂ} (radial : 1≤‖z‖) (j : Fin p.n) :
    let th:=threshold (matrix p.n s 120002) (matrix p.n s 120003)
    let B:=NLARootFirstIndividualPencil.B p.n f
    let F:=NLARootFirstIndividualPencil.F p.n f
    p.radius*th^2*gap^(p.n-1)≤‖(B+((p.radius:ℂ)*z) • F).charpoly.eval (nodes p.n s j)‖ := by
  let X:=matrix p.n s 120002
  let W:=matrix p.n s 120003
  let B:=matrix p.n s 120001
  let l:=nodes p.n s
  let u:=NLAIndividualMatrixVector.readVector p.n f.memory (f.indices 110014)
  let row:=NLAIndividualMatrixVector.readVector p.n f.memory (f.indices 110015)
  let u0:=NLARootTerminalDirection.nominal (W i) (f.registers 129031)
  let v0:=NLARootTerminalDirection.nominal (fun k=>X k i) (f.registers 129032)
  have hn : 1≤p.n:=by have:=p.order;omega
  have ht:=threshold_positive hn X W
  obtain ⟨uc,vc⟩:=adjusted_reference_coordinates X W ref.xw ref.wx u0 v0
  have ul : threshold X W≤‖W.mulVec u j‖:=by
    rw [show u=adjustedColumn X W u0 from d.left,uc]
    exact (coordinateFloor_properties _ ht _).1
  have vl : threshold X W≤‖vecMul row X j‖:=by
    rw [show row=adjustedRow X W v0 from d.right,vc]
    exact (coordinateFloor_properties _ ht _).1
  have tl : p.radius≤‖(p.radius:ℂ)*z‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    exact le_mul_of_one_le_right p.radius_positive.le radial
  have der : gap^(p.n-1)≤‖B.charpoly.derivative.eval (l j)‖:=by
    rw [charpoly_derivative_eval_eigenvalue B X W l ref.wx ref.diag,norm_prod]
    exact NLARootOldPoleSeedDiscriminant.erased_difference_lower _ _ hg nodeGap j
  dsimp only
  rw [show NLARootFirstIndividualPencil.B p.n f=B from old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using ref.live.current)]
  change _≤‖(B+((p.radius:ℂ)*z) • rowOuter u row).charpoly.eval (l j)‖
  rw [old_value_norm B X W l u row ref.wx ref.xw ref.diag,pow_two]
  exact mul_le_mul (mul_le_mul tl (mul_le_mul vl ul ht.le (norm_nonneg _)) (mul_nonneg ht.le ht.le) (norm_nonneg _))
    der (pow_nonneg hg _) (by positivity)

theorem recurrent_inverse_old_distance (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (ref : TerminalBasis p.n s) (d : Directions p.n s f i) {gap : ℝ} (hg : 0≤gap)
    (nodeGap : ∀ a b,a≠b → gap≤‖nodes p.n s a-nodes p.n s b‖)
    {z : ℂ} (radial : 1≤‖z‖) (roots : Fin p.n→ℂ)
    (factor : (NLARootFirstIndividualPencil.B p.n f+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n f).charpoly=
      ∏ k,(Polynomial.X-Polynomial.C (roots k))) (inside : ∀ k,‖roots k‖≤2)
    (window : (H p)⁻¹≤p.radius*(threshold (matrix p.n s 120002) (matrix p.n s 120003))^2*gap^(p.n-1)/(4:ℝ)^(p.n-1)) :
    ∀ k j,‖roots k-nodes p.n s j‖⁻¹≤H p := by
  intro k j
  have ev:=recurrent_old_eval p ref d hg nodeGap radial j
  have hi:=NLARootOldPoleSeparation.eval_product_upper _ roots factor _ (ref.node_norm j) inside k
  rw [norm_sub_rev] at hi
  have raw:=ev.trans hi
  have low := window.trans ((div_le_iff₀ (by positivity)).mpr raw)
  exact reciprocal_distance_upper _ _ _ low (le_refl _)
end NLARootTerminalPhase
end
