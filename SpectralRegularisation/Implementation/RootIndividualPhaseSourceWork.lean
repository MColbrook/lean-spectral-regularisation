module

public import SpectralRegularisation.Implementation.RootIndividualReferenceNormWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhysicalSpectrumWork

@[expose] public section

/-! Construct the analytic source record from the first selected phase and
the norm windows of its two coordinate normalizations. All current roots,
inverse gaps and reference distances follow from this same execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix Polynomial DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootFirstIndividualGain NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLAIndividualCoordinateAdjustment NLAResolventTrueVectors
open scoped BigOperators Matrix.Norms.L2Operator

variable {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ} {A0 : CMatrix p.n}
  {δ : ℝ} {seed : Program} {sel dirs pi ini out : MachineState} {z : ℂ}

theorem phase_basis_size
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini out ticks arena Ab A j z) :
    ‖matrix p.n dirs 120002‖≤(2:ℝ)^basisExponent p.n p.L ∧
      ‖matrix p.n dirs 120003‖≤(2:ℝ)^basisExponent p.n p.L := by
  let hist:=h.prior.prior.direction
  let sl:=hist.first_selection
  have x:=matrix_prefix p.n 120002 sel dirs
    (hist.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))) sl.reference.x_span hist.memory_prefix
  have w:=matrix_prefix p.n 120003 sel dirs
    (hist.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))) sl.reference.w_span hist.memory_prefix
  rw [x,w]
  exact selector_basis_size sl

theorem phase_coordinate_source
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini out ticks arena Ab A j z)
    (normA : ‖A0‖≤1) (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    let ref:=dirPencil h.prior.prior.direction.reference
    let row:=NLAIndividualMatrixVector.readVector p.n dirs.memory (dirs.indices 110015)
    let Q:=normalizedColumn (ref.W.mulVec ref.u) a
    let S:=normalizedRow (Matrix.vecMul row ref.X) b
    (1/2≤‖Q‖ ∧ ‖Q‖≤1) → (1/2≤‖S‖ ∧ ‖S‖≤1) →
    ∃ D : SourceData p.n 1 1,
      D.B=NLARootFirstIndividualPencil.B p.n ini+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini ∧
      D.eigenvals=nodes p.n dirs ∧ D.X₀=ref.X ∧ D.W₀=ref.W ∧ D.Q=Q ∧ D.S=S ∧
      D.F=scalarCore (((p.radius:ℂ)*z)*(a:ℂ)*(b:ℂ)) ∧ D.H=H p ∧
      D.γR=(fun _=>‖Q‖^2) ∧ D.γL=(fun _=>‖S‖^2) := by
  intro ref row Q S qwin swin
  let Z:=(p.radius:ℂ)*z
  let B:=NLARootFirstIndividualPencil.B p.n ini+Z • NLARootFirstIndividualPencil.F p.n ini
  obtain ⟨roots,factor,_,_,gaps,away,dist⟩:=updated_spectral_data h normA
  have g:=phase_geometry h normA
  let history:=h.prior.prior.direction
  obtain ⟨_,_,_,k,cert,_⟩:=NLARootFirstIndividualCall.called_certificate _ _ _ _ _ _ _ _ history h.prior.prior.called
  have uu : ‖euclidean ref.u‖≤1:=cert.norm_left
  have vv : ‖euclidean row‖≤1:=cert.norm_right
  have zr:=phase_radius_square p _ _ _ _ _ _ h.phase
  have z2 : ‖z‖≤2:=by nlinarith only [zr,sq_nonneg (‖z‖-1)]
  have tz : ‖Z‖≤1:=by
    change ‖(p.radius:ℂ)*z‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    have a0:=mul_le_mul_of_nonneg_left z2 p.radius_positive.le
    linarith only [a0,radius_small p,p.delta_half]
  let M:ℝ:=(2:ℝ)^basisExponent p.n p.L
  obtain ⟨xx,ww⟩:=phase_basis_size h
  change ‖ref.X‖≤M at xx
  change ‖ref.W‖≤M at ww
  have m1 : (1:ℝ)≤M:=one_le_pow₀ (by norm_num)
  have hh : 4*M*M≤H p:=original_core_envelope p
  have mh : M≤H p:=le_trans (by nlinarith only [m1,sq_nonneg (M-1)] : M≤4*M*M) hh
  have core:= coordinate_core_bound ref.X ref.W ref.u row a b ha hb Z tz uu vv qwin.1 swin.1
  have cH : ‖scalarCore (Z*(a:ℂ)*(b:ℂ))‖≤H p:=core.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ww (by norm_num : (0:ℝ)≤4)) xx (norm_nonneg _) (by positivity : 0≤4*M)).trans hh)
  have eq:=phase_directions h
  have bsrc : B=ref.X*(diagonal ref.eigenvals+Q*scalarCore (Z*(a:ℂ)*(b:ℂ))*Sᴴ)*ref.W:=by
    dsimp only [B]
    rw [eq.1,eq.2]
    exact reference_matrix ref.B ref.X ref.W ref.eigenvals ref.u row a b ha hb Z ref.hXW ref.hB
  have env:=NLARootSeedInitialEnvelope.dyadic_envelope p.n p.L p.delta p.order p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  have rank1 : 1≤p.n:=by have:=p.order;omega
  let D : SourceData p.n 1 1 := {
    B:=B, X₀:=ref.X, W₀:=ref.W, eigenvals:=ref.eigenvals,
    μ:=roots, Q:=Q, S:=S, F:=scalarCore (Z*(a:ℂ)*(b:ℂ)), H:=H p,
    γR:=fun _=>‖Q‖^2, γL:=fun _=>‖S‖^2,
    dimension:=p.order, inverse:=ref.hWX, matrix:=bsrc, factor:=factor, simple:=selected_simple h,
    matrixNorm:=g.2.1, referenceNorm:=history.reference.node_norm, H_large:=env.1, dimension_H:=env.2.1,
    rightRank:=rank1, leftRank:=rank1, Q_norm:=qwin.2, S_norm:=swin.2, F_norm:=cH,
    X_norm:=xx.trans mh, W_norm:=ww.trans mh, gaps:=gaps, away:=away, referenceDistances:=dist,
    rightGram:=singleton_gram Q, leftGram:=singleton_gram S,
    rightGramLower:=fun _=>by nlinarith only [qwin.1,sq_nonneg (‖Q‖-1/2)],
    leftGramLower:=fun _=>by nlinarith only [swin.1,sq_nonneg (‖S‖-1/2)] }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end NLARootIndividualReference
end
