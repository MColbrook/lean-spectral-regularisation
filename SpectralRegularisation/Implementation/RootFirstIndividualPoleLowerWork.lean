module

public import SpectralRegularisation.Implementation.RootFirstIndividualSourceGainWork
public import SpectralRegularisation.Implementation.RootOldPoleSeparationWork

@[expose] public section

/-! Quantitative separation at every old reference eigenvalue uses the
coordinate floor and the actual phase radius. A nonzero test by itself
would give no lower bound for the precision required at adoption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAIndividualCoordinateAdjustment NLARootFirstIndividualGain NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator BigOperators

theorem old_value_norm {n : ℕ} (B X W : CMatrix n) (l u row : Fin n→ℂ)
    (wx : W*X=1) (xw : X*W=1) (diag : B=X*diagonal l*W) (t : ℂ) (i : Fin n) :
    ‖(B+t • rowOuter u row).charpoly.eval (l i)‖=
      ‖t‖*(‖vecMul row X i‖*‖W.mulVec u i‖)*‖B.charpoly.derivative.eval (l i)‖ := by
  let v:=fun j=>star (row j)
  have root : B.charpoly.eval (l i)=0 :=
    (isRoot_of_diagonalization_iff B X W l wx diag _).mpr ⟨i,rfl⟩
  rw [adjusted_outer,charpoly_rankOne_affine,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,root,
    rankOnePencilCoefficient_eval_eigenvalue B X W l xw wx diag,basisProjector_overlap_factor]
  simp only [star_star,zero_sub,norm_neg,norm_mul,mul_assoc]
  rfl

theorem phase_old_lower {backend : NLAExternalUniformMatrixBackend.UniformBackend}
    {n ticks arena Ab A j : ℕ} {A0 : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (i : Fin n) :
    let th:=threshold (matrix n directions 120002) (matrix n directions 120003)
    let l:=nodes n directions
    let B:=NLARootFirstIndividualPencil.B n initial
    let F:=NLARootFirstIndividualPencil.F n initial
    p.radius*th^2*(δ/(8*(n:ℝ)))^(n-1)≤‖(B+((p.radius:ℂ)*z) • F).charpoly.eval (l i)‖ := by
  let history:=h.prior.prior.direction
  let ref:=history.reference
  let X:=matrix n directions 120002
  let W:=matrix n directions 120003
  let B:=NLARootFirstIndividualPencil.B n directions
  let l:=nodes n directions
  let u:=NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110014)
  let row:=NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110015)
  let u0:=NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110010)
  let v0:=NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110011)
  obtain ⟨large,_,_,k,cert,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ history h.prior.prior.called
  have hn : 1≤n:=by omega
  have hd : 0<δ:=history.first_selection.parameter_delta ▸ p.delta_positive
  have hg : 0≤δ/(8*(n:ℝ)):=by positivity
  have ht:=threshold_positive hn X W
  obtain ⟨uc,vc⟩:=adjusted_reference_coordinates X W ref.inverse.1 ref.inverse.2 u0 v0
  have ul : threshold X W≤‖W.mulVec u i‖:=by rw [show u=adjustedColumn X W u0 from cert.left_formula,uc];exact (coordinateFloor_properties _ ht _).1
  have vl : threshold X W≤‖vecMul row X i‖:=by rw [show row=adjustedRow X W v0 from cert.right_formula,vc];exact (coordinateFloor_properties _ ht _).1
  have tl : p.radius≤‖(p.radius:ℂ)*z‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    exact le_mul_of_one_le_right p.radius_positive.le h.phase.radius.1
  have der : (δ/(8*(n:ℝ)))^(n-1)≤‖B.charpoly.derivative.eval (l i)‖:=by
    rw [charpoly_derivative_eval_eigenvalue B X W l ref.inverse.2 ref.diagonalization,norm_prod]
    exact NLARootOldPoleSeedDiscriminant.erased_difference_lower _ _ hg ref.node_gap i
  have d:=phase_directions h
  dsimp only
  rw [d.1,d.2]
  change _ ≤ ‖(B+((p.radius:ℂ)*z) • rowOuter u row).charpoly.eval (l i)‖
  rw [old_value_norm B X W l u row ref.inverse.2 ref.inverse.1 ref.diagonalization,pow_two]
  exact mul_le_mul (mul_le_mul tl (mul_le_mul vl ul ht.le (norm_nonneg _)) (mul_nonneg ht.le ht.le) (norm_nonneg _))
    der (pow_nonneg hg _) (by positivity)

end NLARootFirstIndividualUpdate
end
