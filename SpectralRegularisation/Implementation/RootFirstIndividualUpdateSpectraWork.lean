module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseEndpointWork

@[expose] public section

/-! On the first individual step the proxy is zero, so the same selected
scalar certifies the adjusted direction for both matrix updates. Its
new spectrum is simple and misses every old eigenvalue. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix Polynomial DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootFirstIndividualPhase NLARootLocalStagePotential
variable {backend : UniformBackend} {n ticks arena Ab A j : ℕ}
  {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program} {p : Parameters}
  {selected directions pencilInput initial f : MachineState} {z : ℂ}

theorem adjusted_phase
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z) :
    PhaseChoice p (point p initial) (NLARootFirstIndividualPencil.F p.n initial)
      (NLARootFirstIndividualPencil.F p.n initial) Ab 0 z := by
  refine ⟨?_,h.phase.budget,h.phase.radius,?_⟩
  · simp [point,coefficient]
  · intro w hw
    simpa [point,coefficient] using h.phase.weighted w hw

theorem scalar_ne_zero
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z) :
    (p.radius:ℂ)*z≠0 := by
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr p.radius_positive.ne')
  intro hz
  have := h.phase.radius.1
  rw [hz,norm_zero] at this
  linarith

theorem adjusted_outer {m : ℕ} (u row : Fin m→ℂ) :
    rowOuter u row=outerProduct u (fun i=>star (row i)) := by
  ext i j
  simp [rowOuter,outerProduct]

theorem avoids_old_values {m : ℕ} (B X W : CMatrix m) (l u row : Fin m→ℂ)
    (wx : W*X=1) (xw : X*W=1) (diag : B=X*diagonal l*W)
    (inj : Function.Injective l) (left : ∀ i,W.mulVec u i≠0)
    (right : ∀ i,vecMul row X i≠0) (t : ℂ) (ht : t≠0) (i : Fin m) :
    ¬(B+t • rowOuter u row).charpoly.IsRoot (l i) := by
  let v:=fun i=>star (row i)
  have eqF : rowOuter u row=outerProduct u v:=adjusted_outer u row
  have root : B.charpoly.eval (l i)=0 :=
    (isRoot_of_diagonalization_iff B X W l wx diag _).mpr ⟨i,rfl⟩
  change (B+t • rowOuter u row).charpoly.eval (l i)≠0
  rw [eqF,charpoly_rankOne_affine,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,root,
    rankOnePencilCoefficient_eval_eigenvalue B X W l xw wx diag,basisProjector_overlap_factor]
  simp only [v,star_star,zero_sub,neg_ne_zero]
  exact mul_ne_zero ht (mul_ne_zero (mul_ne_zero (right i) (left i))
    (charpoly_derivative_eval_eigenvalue_ne_zero B X W l wx diag inj i))

theorem source_avoids
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z)
    (i : Fin n) :
    ¬(NLARootFirstIndividualPencil.B n initial+
        ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F n initial).charpoly.IsRoot
      (NLARootLiteralFirstSelection.nodes n pencilInput i) := by
  rw [current_direction h.prior,current_matrix h.prior]
  let ref:=h.prior.prior.reference
  apply avoids_old_values _ _ _ _ _ _ ref.inverse.2 ref.inverse.1 ref.diagonalization ref.injective
  · intro i
    rw [←h.prior.left_coordinates]
    exact (h.prior.coordinates_nonzero i).1
  · intro i
    rw [←h.prior.right_coordinates]
    exact (h.prior.coordinates_nonzero i).2
  · exact scalar_ne_zero h

theorem discriminant_retained
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z) :
    (9/10:ℝ)*‖(NLARootFirstIndividualPencil.B p.n initial).charpoly.discr‖ ≤
      ‖(NLARootFirstIndividualPencil.B p.n initial+
        ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n initial).charpoly.discr‖ := by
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
  have gain:= (adjusted_phase h).weighted _ hw'
  simp only [point,coefficient,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,mul_zero,neg_zero,
    Complex.exp_zero,mul_one,cancel] at gain
  rw [eval 0,zero_smul,add_zero,eval w] at inner
  exact (mul_le_mul_of_nonneg_left inner (by norm_num : 0≤(9/10:ℝ))).trans gain

theorem selected_simple
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z) :
    (NLARootFirstIndividualPencil.B n initial+
        ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F n initial).charpoly.Separable := by
  have dim:=h.prior.parameters.1
  subst n
  have lower:=discriminant_retained h
  have old:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero
    _ (NLARootFirstIndividualPencil.B p.n initial).charpoly_monic h.prior.reference.simple
  have pos:=mul_pos (by norm_num : (0:ℝ)<9/10) (norm_pos_iff.mpr old)
  by_contra hs
  have hz:=(monic_discriminant_zero_iff_not_separable _ (Matrix.charpoly_monic _) (by
    simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin];have:=p.order;omega)).2 hs
  rw [hz,norm_zero] at lower
  exact (not_lt_of_ge lower) pos

end NLARootFirstIndividualUpdate
end
