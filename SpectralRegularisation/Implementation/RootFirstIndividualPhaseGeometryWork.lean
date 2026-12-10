module

public import SpectralRegularisation.Implementation.RootFirstIndividualPoleLowerWork
public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork

@[expose] public section

/-! The phase step leaves the input ball by less than a third of its
tolerance. Its retained discriminant gives the original H bound on
inverse gaps without replacing the simple spectrum by a dense oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix Polynomial DeterministicSpectralRegularisation NLARootFirstIndividualGain NLARootLocalStagePotential
  NLARootLiteralFirstSelection NLAExternalUniformMatrixBackend NLAIndividualCoordinateAdjustment
  NLARootOldPoleInitialBounds
open scoped Matrix.Norms.L2Operator BigOperators

theorem phase_geometry {backend : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend p.n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
    ‖B-A0‖<δ/3 ∧ ‖B‖≤2 ∧ G0 p ≤ ‖B.charpoly.discr‖ ∧
      ∀ roots : Fin p.n→ℂ,B.charpoly=∏ i,(Polynomial.X-Polynomial.C (roots i)) →
        (∀ i,‖roots i‖≤2) ∧ (∀ i j,i≠j → ‖roots i-roots j‖⁻¹≤H p) := by
  let history:=h.prior.prior.direction
  let D:=dirPencil history.reference
  obtain ⟨_,_,_,k,cert,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ history h.prior.prior.called
  have d:=phase_directions h
  have dir : NLARootFirstIndividualPencil.F p.n initial=outerProduct D.u D.v :=
    d.2.trans (adjusted_outer _ _)
  have u:=cert.norm_left
  change ‖euclidean D.u‖≤1 at u
  have v : ‖euclidean D.v‖≤1 := (euclidean_star_norm _).le.trans cert.norm_right
  have sizeOuter:=NLARootOldPoleDiscriminant.outer_norm_le_one D.u D.v u v
  rw [←dir] at sizeOuter
  have zr:=phase_radius_square p _ _ _ _ _ _ h.phase
  have z2 : ‖z‖≤2:=by nlinarith only [zr,sq_nonneg (‖z‖-1)]
  have step : ‖((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial‖≤2*p.radius := by
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    calc
      _ ≤ (p.radius*2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left z2 p.radius_positive.le) sizeOuter
        (norm_nonneg _) (mul_nonneg p.radius_positive.le (by norm_num))
      _ = _ := by ring
  have eδ:=history.first_selection.parameter_delta
  have budget:=radius_small p
  rw [eδ] at budget
  have hd : 0<δ:=eδ ▸ p.delta_positive
  have hu : δ<1/2:=eδ ▸ p.delta_half
  have budget' : 2*p.radius≤δ/1024:=by linarith only [budget,hd]
  let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
  have err : ‖B-A0‖<δ/3:=seed_update_error _ _ _ _ _ hd h.prior.reference.error step budget'
  have nb : ‖B‖≤2:=seed_update_norm _ _ _ _ _ hd hu normA h.prior.reference.error step budget'
  have base:=NLARootOldPoleSeedDiscriminant.paper_G0_lower (by have:=p.order;omega : 1≤p.n) _ _ _ _
    h.prior.reference.inverse.2 h.prior.reference.diagonalization δ hd h.prior.reference.node_gap
  have d0:=discriminant_retained h
  have g : G0 p≤‖B.charpoly.discr‖:=by
    rw [←eδ] at base
    change 16*G0 p≤‖(NLARootFirstIndividualPencil.B p.n initial).charpoly.discr‖ at base
    change _≤‖B.charpoly.discr‖ at d0
    linarith only [base,d0,G0_positive p]
  refine ⟨err,nb,g,?_⟩
  intro roots fac
  constructor
  · intro i
    apply (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ _).trans nb
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · apply NLARootOldPoleReferenceDistance.initial_root_gap_bounds p.delta p.order p.level_positive
      p.delta_positive p.level_cover B roots fac nb
    exact g

end NLARootFirstIndividualUpdate
end
