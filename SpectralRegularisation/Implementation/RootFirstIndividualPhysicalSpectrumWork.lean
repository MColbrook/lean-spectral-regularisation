module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseGeometryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPoleDistanceWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateAdvanceWork

@[expose] public section

/-! The matrix and proxy at the two physical output addresses satisfy
the root and gap bounds for the next reference computation. The
factorization is a proof witness and does not provide input to the RAM. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix Polynomial DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAMatrixMemoryRefinement NLARootFirstIndividualGain
open scoped BigOperators Matrix.Norms.L2Operator

theorem updated_spectral_data {backend : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend p.n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
    ∃ roots : Fin p.n→ℂ,B.charpoly=∏ i,(X-C (roots i)) ∧ Function.Injective roots ∧
      (∀ i,‖roots i‖≤2) ∧ (∀ i j,i≠j → ‖roots i-roots j‖⁻¹≤H p) ∧
      (∀ i j,roots i≠NLARootLiteralFirstSelection.nodes p.n directions j) ∧
      (∀ i j,‖roots i-NLARootLiteralFirstSelection.nodes p.n directions j‖⁻¹≤H p) := by
  dsimp only
  let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
  obtain ⟨r,fac⟩:=exists_charpoly_root_factorization B
  have simple : B.charpoly.Separable:=selected_simple h
  have inj:=fac ▸ simple
  obtain ⟨norms,gaps⟩:=(phase_geometry h normA).2.2.2 r fac
  refine ⟨r,fac,inj.injective_of_prod_X_sub_C,norms,gaps,?_,phase_inverse_reference_distance h r fac norms⟩
  intro i j he
  have ev:=phase_old_lower h j
  have er : B.charpoly.eval (r i)=0 := by
    rw [fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [he] at er
  change _≤‖B.charpoly.eval _‖ at ev
  rw [er,norm_zero] at ev
  have th:=NLAIndividualCoordinateAdjustment.threshold_positive (by have:=p.order;omega : 1≤p.n)
    (NLARootLiteralFirstSelection.matrix p.n directions 120002) (NLARootLiteralFirstSelection.matrix p.n directions 120003)
  have hd : 0<δ:=h.prior.prior.direction.first_selection.parameter_delta ▸ p.delta_positive
  have hn : (0:ℝ)<(p.n:ℝ):=by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  exact (not_lt_of_ge ev) (by have:=p.radius_positive;positivity)

theorem physical_spectral_data {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {backend : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ} {A0 : CMatrix p.n}
    {δ : ℝ} {seed : Program} {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend p.n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (normA : ‖A0‖≤1) :
    ∃ t f,execute (pairProgram sch) t {a with pc:=0}=some f ∧ Halted (pairProgram sch) f ∧
      t≤29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2 ∧
      let B:=readMatrix f.memory (f.indices 127205) p.n
      let E:=readMatrix f.memory (f.indices 111013) p.n
      B-E=NLARootFirstIndividualPencil.B p.n initial ∧ ‖B-A0‖<δ/3 ∧ ‖B‖≤2 ∧
        G0 p≤‖B.charpoly.discr‖ ∧ B.charpoly.Separable ∧
        ∃ roots : Fin p.n→ℂ,B.charpoly=∏ i,(X-C (roots i)) ∧ Function.Injective roots ∧
          (∀ i,‖roots i‖≤2) ∧ (∀ i j,i≠j → ‖roots i-roots j‖⁻¹≤H p) ∧
          (∀ i j,roots i≠NLARootLiteralFirstSelection.nodes p.n directions j) ∧
          (∀ i j,‖roots i-NLARootLiteralFirstSelection.nodes p.n directions j‖⁻¹≤H p) := by
  obtain ⟨t,f,ex,halt,clock,_,_,_,_,_,B,_,be,simpB,_⟩:=advance_from_phase sch hq h
  obtain ⟨near,size,discr,_⟩:=phase_geometry h normA
  refine ⟨t,f,ex,halt,clock,be,?_,?_,?_,simpB,?_⟩
  all_goals rw [B]
  exacts [near,size,discr,updated_spectral_data h normA]

end NLARootFirstIndividualUpdate
end
