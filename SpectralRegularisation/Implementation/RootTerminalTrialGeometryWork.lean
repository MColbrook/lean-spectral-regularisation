module

public import SpectralRegularisation.Implementation.RootTerminalOldDistanceWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseGeometryWork

@[expose] public section
/-! Transport of the first terminal trial into the manuscript's H reference.
The circle-maximum argument and the input-ball estimate are those of
RootFirstIndividualUpdateSpectraWork and RootFirstIndividualPhaseGeometryWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix Polynomial DeterministicSpectralRegularisation NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLARootFirstIndividualGain NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection
  NLARootOldPoleInitialBounds NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem phase_retention (p : Parameters) (initial : MachineState) {Ab : ℕ} {z : ℂ}
    (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n initial,0⟩
      (NLARootFirstIndividualPencil.F p.n initial) (NLARootFirstIndividualPencil.F p.n initial) Ab 0 z) :
    (9/10:ℝ)*‖(NLARootFirstIndividualPencil.B p.n initial).charpoly.discr‖ ≤
      ‖(NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial).charpoly.discr‖ := by
  let B:=NLARootFirstIndividualPencil.B p.n initial
  let u:=NLAIndividualMatrixVector.readVector p.n initial.memory (initial.indices 110014)
  let row:=NLAIndividualMatrixVector.readVector p.n initial.memory (initial.indices 110015)
  let v:=fun i=>star (row i)
  let g:=pencilDiscriminantPolynomial B u v
  have pos : 1≤p.n:=by have:=p.order;omega
  have eval (t : ℂ) : g.eval t=(B+t • NLARootFirstIndividualPencil.F p.n initial).charpoly.discr := by
    rw [show NLARootFirstIndividualPencil.F p.n initial=outerProduct u v from adjusted_outer u row]
    exact pencilDiscriminantPolynomial_eval pos B u v t
  obtain ⟨w,hw,maximal⟩:=NLACirclePhaseSampling.exists_polynomial_circle_max g p.radius p.radius_positive
  have inner:=NLAPolynomialCircleBounds.circle_bound_inside g p.radius ‖g.eval w‖ p.radius_positive maximal
    0 (by simpa using p.radius_positive.le)
  have hw' : ‖w/(p.radius:ℂ)‖=1 := by
    rw [norm_div,hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive,div_self p.radius_positive.ne']
  have cancel : (p.radius:ℂ)*(w/(p.radius:ℂ))=w := by
    field_simp [Complex.ofReal_ne_zero.mpr p.radius_positive.ne']
  have gain:= ph.weighted _ hw'
  simp only [coefficient,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,mul_zero,neg_zero,
    Complex.exp_zero,mul_one,cancel] at gain
  rw [eval 0,zero_smul,add_zero,eval w] at inner
  exact (mul_le_mul_of_nonneg_left inner (by norm_num : 0≤(9/10:ℝ))).trans gain

theorem trial_geometry (p : Parameters) {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s initial : MachineState} {i : Fin p.n} {Ab : ℕ} {z : ℂ}
    (h : Result p.n A0 δ seed p s) (d : Directions p.n s initial i) (normA : ‖A0‖≤1)
    (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n initial,0⟩
      (NLARootFirstIndividualPencil.F p.n initial) (NLARootFirstIndividualPencil.F p.n initial) Ab 0 z) :
    let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
    ‖B-A0‖<δ/3 ∧ ‖B‖≤2 ∧ G0 p ≤ ‖B.charpoly.discr‖ ∧
      ∀ roots : Fin p.n→ℂ,B.charpoly=∏ k,(Polynomial.X-Polynomial.C (roots k)) →
        (∀ k,‖roots k‖≤2) ∧ (∀ k l,k≠l → ‖roots k-roots l‖⁻¹≤H p) ∧
        ∀ k j,‖roots k-nodes p.n s j‖⁻¹≤H p := by
  let ref:=current_reference h.reference d
  let r:=h.reference
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) r.inverse.1 r.inverse.2 r.diagonalization r.injective i
    (initial.registers 129031) (initial.registers 129032)
  have dir : NLARootFirstIndividualPencil.F p.n initial=outerProduct D.u D.v:=by
    unfold NLARootFirstIndividualPencil.F
    rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer];rfl
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ r.inverse.1 r.inverse.2 i
    _ _ d.row_lower d.row_upper d.col_lower d.col_upper
  have vnorm : ‖euclidean D.v‖≤1 := (euclidean_star_norm _).le.trans mk.2.1
  have sizeOuter:=NLARootOldPoleDiscriminant.outer_norm_le_one D.u D.v mk.1 vnorm
  rw [←dir] at sizeOuter
  have zr:=phase_radius_square p _ _ _ _ _ _ ph
  have z2 : ‖z‖≤2:=by nlinarith only [zr,sq_nonneg (‖z‖-1)]
  have step : ‖((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial‖≤2*p.radius := by
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    calc
      _ ≤ (p.radius*2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left z2 p.radius_positive.le) sizeOuter
        (norm_nonneg _) (mul_nonneg p.radius_positive.le (by norm_num))
      _ = _ := by ring
  have eδ:=h.parameter_delta
  have budget:=radius_small p
  rw [eδ] at budget
  have hd : 0<δ:=eδ ▸ p.delta_positive
  have hu : δ<1/2:=eδ ▸ p.delta_half
  have budget' : 2*p.radius≤δ/1024:=by linarith only [budget,hd]
  let B:=NLARootFirstIndividualPencil.B p.n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial
  have err : ‖B-A0‖<δ/3:=seed_update_error _ _ _ _ _ hd ref.error step budget'
  have nb : ‖B‖≤2:=seed_update_norm _ _ _ _ _ hd hu normA ref.error step budget'
  have base:=NLARootOldPoleSeedDiscriminant.paper_G0_lower (by have:=p.order;omega : 1≤p.n) _ _ _ _
    ref.inverse.2 ref.diagonalization δ hd ref.node_gap
  have d0:=phase_retention p initial ph
  have g : G0 p≤‖B.charpoly.discr‖:=by
    rw [←eδ] at base
    change 16*G0 p≤‖(NLARootFirstIndividualPencil.B p.n initial).charpoly.discr‖ at base
    change _≤‖B.charpoly.discr‖ at d0
    linarith only [base,d0,G0_positive p]
  refine ⟨err,nb,g,?_⟩
  intro roots fac
  have inside : ∀ i,‖roots i‖≤2:=by
    intro i
    apply (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ _).trans nb
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  refine ⟨inside,?_,inverse_old_distance p h d ph.radius.1 roots fac inside⟩
  apply NLARootOldPoleReferenceDistance.initial_root_gap_bounds p.delta p.order p.level_positive
      p.delta_positive p.level_cover B roots fac nb
  exact g

end NLARootTerminalContinuation
end
