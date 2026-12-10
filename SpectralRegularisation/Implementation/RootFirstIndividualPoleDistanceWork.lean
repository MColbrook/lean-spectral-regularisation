module

public import SpectralRegularisation.Implementation.RootFirstIndividualSeedSizeWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPoleLowerWork

@[expose] public section

/-! Turn the quantitative first-step pole evaluations into the manuscript's
reciprocal distance envelope, at the original radius and level. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootOldPoleEnvelopeAlgebra NLARootOldPoleReferenceDistance NLARootOldPoleRadiusDyadic
  NLARootSeedTriangularSubstitutionDyadic NLARootFirstIndividualGain NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem floor_margin (n L : ℕ) (hn : 2≤n) (hL : 1≤L) :
    (42+5*L)+2*floorExponent n L+L*(n-1)+2*(n-1)≤(256*n*L)^8 := by
  apply le_trans _ (paper_exponent_margin n L hn hL)
  have ng : 1≤n*n:=Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ll : L≤n*n*L:=by simpa using Nat.mul_le_mul_right L ng
  have n2 : n≤n*n:=by simpa using Nat.mul_le_mul_left n (show 1≤n by omega)
  have m : n*n≤n*n*L:=by simpa using Nat.mul_le_mul_left (n*n) hL
  have prod : L*(n-1)≤n*n*L:=by rw [Nat.mul_comm L _];exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans n2)
  unfold floorExponent basisExponent
  nlinarith only [prod,ll,m,n2,hn,hL,Nat.sub_le n 1]

theorem phase_inverse_reference_distance {backend : NLAExternalUniformMatrixBackend.UniformBackend}
    {n ticks arena Ab A j : ℕ} {A0 : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters}
    {selected directions pencilInput initial a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result backend n A0 δ seed p selected directions pencilInput initial a ticks arena Ab A j z)
    (roots : Fin n→ℂ)
    (factor : (NLARootFirstIndividualPencil.B n initial+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F n initial).charpoly=
      ∏ i,(Polynomial.X-Polynomial.C (roots i)))
    (inside : ∀ i,‖roots i‖≤2) :
    ∀ i j, ‖roots i-nodes n directions j‖⁻¹≤H p := by
  let hist:=h.prior.prior.direction
  let sel:=hist.first_selection
  let ref:=hist.reference
  have hn:=sel.parameter_n
  subst n
  have hd:=p.delta_positive
  have hu : p.delta≤1:=by linarith only [p.delta_half]
  have eδ:=sel.parameter_delta
  have order:=cover_dimension p.n p.L p.delta hd hu p.level_cover
  have one : 1≤p.n:=by have:=p.order;omega
  have r1 : p.radius≤1:=by linarith only [radius_small p,p.delta_half]
  have rad:=radius_lower p.delta p.radius one p.level_positive (paperM_bounds p).1 hd hu p.level_cover
    p.radius_positive r1 p.radius_next
  have seedgap:=seed_gap_lower_cover p.delta one hd p.level_cover
  have xs:=NLARootLiteralFirstSelection.matrix_prefix p.n 120002 selected directions
    (hist.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))) sel.reference.x_span hist.memory_prefix
  have ws:=NLARootLiteralFirstSelection.matrix_prefix p.n 120003 selected directions
    (hist.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))) sel.reference.w_span hist.memory_prefix
  obtain ⟨xc,wc⟩:=selector_basis_size sel
  rw [←xs] at xc
  rw [←ws] at wc
  have th:=floor_lower _ _ one order xc wc
  intro i j
  have eval:=phase_old_lower h j
  have hi:=NLARootOldPoleSeparation.eval_product_upper _ roots factor _ (ref.node_norm j) inside i
  rw [norm_sub_rev] at hi
  have dist :=eval.trans hi
  rw [←eδ] at dist
  have lower:=pole_distance_dyadic p.radius _ _ (p.delta/(8*(p.n:ℝ))) ‖roots i-nodes p.n directions j‖
    p.n (42+5*p.L) (floorExponent p.n p.L) p.L rad th th seedgap
    ((div_le_iff₀ (by positivity)).2 (by simpa only [pow_two,mul_assoc] using dist))
  exact reciprocal_distance_upper _ _ _ lower (floor_margin _ _ p.order p.level_positive)

end NLARootFirstIndividualUpdate
end
