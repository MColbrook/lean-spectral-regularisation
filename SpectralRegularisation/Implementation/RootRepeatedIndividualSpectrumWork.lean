module

public import SpectralRegularisation.Implementation.RootSecondIndividualOldValueLowerWork
public import SpectralRegularisation.Implementation.RootRepeatedTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootSecondIndividualTrialGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem repeated_trial_spectrum {p : Parameters} {A : CMatrix p.n} {dir sel b r f g : MachineState}
    {z y : ℂ} {k Ab dt : ℕ} {δ : ℝ} {seed : Program}
    (origin : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt)
    (h : SelectedAgain p A dir z b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (normA : ‖A‖≤1) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let trial:=phasePoint p x F F y
    let th:=threshold (physicalX p.n b) (physicalW p.n b)
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
      frob trial.E<p.delta/(2:ℝ)^10 ∧ ‖trial.B-A‖<p.delta/3 ∧ ‖trial.B‖<2 ∧
      G0 p<‖trial.B.charpoly.discr‖ ∧ trial.B.charpoly.Separable ∧
      ∃ roots : Fin p.n→ℂ,trial.B.charpoly=∏ i,(Polynomial.X-Polynomial.C (roots i)) ∧ Function.Injective roots ∧
        (∀ i,‖roots i‖≤2) ∧ (∀ i j,i≠j → ‖roots i-roots j‖⁻¹≤H p) ∧
        (∀ i j,roots i≠physicalValues p.n b j) ∧
        (∀ i j,p.radius*th^2*(((2:ℝ)^oldGapExponent p)⁻¹)^(p.n-1)/(4:ℝ)^(p.n-1)≤
          ‖roots i-physicalValues p.n b j‖) :=by
  intro F x trial th phase
  obtain ⟨nz,_,norm⟩:=trial_size_and_simple h frame res wt normA phase
  obtain ⟨gain,avoid⟩:=trial_gain_avoid h flag acc frame res wt y phase
  have mass : 0≤(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight r i:ℝ))/100:=by positivity
  obtain ⟨energy,near,size,disc,simple⟩:=trial_budget origin h normA F y nz norm (by linarith only [gain,mass])
  obtain ⟨roots,fac⟩:=exists_charpoly_root_factorization trial.B
  have inj:=fac ▸ simple
  have root (i : Fin p.n) : trial.B.charpoly.IsRoot (roots i):=by
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have norms (i : Fin p.n) : ‖roots i‖≤2:=
    (NLASpectralBounds.charpoly_root_norm_le_matrix_norm trial.B _ (root i)).trans norm
  have gaps:=NLARootOldPoleReferenceDistance.initial_root_gap_bounds p.delta p.order p.level_positive
    p.delta_positive p.level_cover trial.B roots fac norm disc.le
  have olds:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ h.installed.1.left_inverse
    h.installed.1.diagonalization h.installed.2.2.2.1.le
  refine ⟨energy,near,size,disc,simple,roots,fac,inj.injective_of_prod_X_sub_C,norms,gaps,?_,?_⟩
  · intro i j eq
    exact avoid j (eq ▸ root i)
  · intro i j
    have ev:=repeated_old_value_lower h frame res wt phase j
    have hi:=NLARootOldPoleSeparation.eval_product_upper _ roots fac _ (olds j) norms i
    rw [norm_sub_rev] at hi
    exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using ev.trans hi)
end NLARootIndividualReference
end
