module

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

theorem old_eval (p : Parameters) {A : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f : MachineState} {i : Fin p.n} (h : Result p.n A δ seed p s) (d : Directions p.n s f i)
    {z : ℂ} (radial : 1≤‖z‖) (j : Fin p.n) :
    let th:=threshold (matrix p.n s 120002) (matrix p.n s 120003)
    let B:=NLARootFirstIndividualPencil.B p.n f
    let F:=NLARootFirstIndividualPencil.F p.n f
    p.radius*th^2*(δ/(8*(p.n:ℝ)))^(p.n-1)≤‖(B+((p.radius:ℂ)*z) • F).charpoly.eval (nodes p.n s j)‖ := by
  let ref:=h.reference
  let X:=matrix p.n s 120002
  let W:=matrix p.n s 120003
  let B:=matrix p.n s 120001
  let l:=nodes p.n s
  let u:=NLAIndividualMatrixVector.readVector p.n f.memory (f.indices 110014)
  let row:=NLAIndividualMatrixVector.readVector p.n f.memory (f.indices 110015)
  let u0:=NLARootTerminalDirection.nominal (W i) (f.registers 129031)
  let v0:=NLARootTerminalDirection.nominal (fun k=>X k i) (f.registers 129032)
  have hd : 0<δ:=h.parameter_delta ▸ p.delta_positive
  have hn : 1≤p.n:=by have:=p.order;omega
  have hg : 0≤δ/(8*(p.n:ℝ)):=by positivity
  have ht:=threshold_positive hn X W
  obtain ⟨uc,vc⟩:=adjusted_reference_coordinates X W ref.inverse.1 ref.inverse.2 u0 v0
  have ul : threshold X W≤‖W.mulVec u j‖:=by
    rw [show u=adjustedColumn X W u0 from d.left,uc]
    exact (coordinateFloor_properties _ ht _).1
  have vl : threshold X W≤‖vecMul row X j‖:=by
    rw [show row=adjustedRow X W v0 from d.right,vc]
    exact (coordinateFloor_properties _ ht _).1
  have tl : p.radius≤‖(p.radius:ℂ)*z‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    exact le_mul_of_one_le_right p.radius_positive.le radial
  have der : (δ/(8*(p.n:ℝ)))^(p.n-1)≤‖B.charpoly.derivative.eval (l j)‖:=by
    rw [charpoly_derivative_eval_eigenvalue B X W l ref.inverse.2 ref.diagonalization,norm_prod]
    exact NLARootOldPoleSeedDiscriminant.erased_difference_lower _ _ hg ref.node_gap j
  dsimp only
  rw [show NLARootFirstIndividualPencil.B p.n f=B from old_matrix d _ d.current_B ref.b_span]
  change _≤‖(B+((p.radius:ℂ)*z) • rowOuter u row).charpoly.eval (l j)‖
  rw [old_value_norm B X W l u row ref.inverse.2 ref.inverse.1 ref.diagonalization,pow_two]
  exact mul_le_mul (mul_le_mul tl (mul_le_mul vl ul ht.le (norm_nonneg _)) (mul_nonneg ht.le ht.le) (norm_nonneg _))
    der (pow_nonneg hg _) (by positivity)

theorem inverse_old_distance (p : Parameters) {A : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f : MachineState} {i : Fin p.n} (h : Result p.n A δ seed p s) (d : Directions p.n s f i)
    {z : ℂ} (radial : 1≤‖z‖) (roots : Fin p.n→ℂ)
    (factor : (NLARootFirstIndividualPencil.B p.n f+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n f).charpoly=
      ∏ k,(Polynomial.X-Polynomial.C (roots k))) (inside : ∀ k,‖roots k‖≤2) :
    ∀ k j, ‖roots k-nodes p.n s j‖⁻¹≤H p := by
  have hd:=p.delta_positive
  have hu : p.delta≤1:=by linarith only [p.delta_half]
  have order:=cover_dimension p.n p.L p.delta hd hu p.level_cover
  have one : 1≤p.n:=by have:=p.order;omega
  have r1 : p.radius≤1:=by linarith only [radius_small p,p.delta_half]
  have rad:=radius_lower p.delta p.radius one p.level_positive (paperM_bounds p).1 hd hu p.level_cover
    p.radius_positive r1 p.radius_next
  have seedgap:=seed_gap_lower_cover p.delta one hd p.level_cover
  obtain ⟨xc,wc⟩:=selector_basis_size h
  have th:=floor_lower _ _ one order xc wc
  intro k j
  have ev:=old_eval p h d radial j
  have hi:=NLARootOldPoleSeparation.eval_product_upper _ roots factor _ (h.reference.node_norm j) inside k
  rw [norm_sub_rev] at hi
  have dist:=ev.trans hi
  rw [←h.parameter_delta] at dist
  have lower:=pole_distance_dyadic p.radius _ _ (p.delta/(8*(p.n:ℝ))) ‖roots k-nodes p.n s j‖
    p.n (42+5*p.L) (floorExponent p.n p.L) p.L rad th th seedgap
    ((div_le_iff₀ (by positivity)).2 (by simpa only [pow_two,mul_assoc] using dist))
  exact reciprocal_distance_upper _ _ _ lower (floor_margin _ _ p.order p.level_positive)

end NLARootTerminalPhase
end
