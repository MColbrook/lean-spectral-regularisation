module

public import SpectralRegularisation.Implementation.RootTerminalTrialGeometryWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseSourceWork

@[expose] public section
/-! An actual first terminal choice supplies the data and bounds of the
rank-one reference change, including the two separate normalization factors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix Polynomial DeterministicSpectralRegularisation NLARootFirstIndividualUpdate
  NLARootLiteralFirstSelection NLARootFirstIndividualGain NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootTerminalDirection
  NLARootOldPoleInitialBounds NLAIndividualCoordinateAdjustment NLAResolventTrueVectors
  NLARootIndividualReference NLAIndividualMatrixVector
open scoped Matrix.Norms.L2Operator BigOperators

theorem terminal_reference_source (p : Parameters) {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {s f : MachineState} {i : Fin p.n} {Ab : ℕ} {z : ℂ}
    (h : Result p.n A0 δ seed p s) (d : Directions p.n s f i) (normA : ‖A0‖≤1)
    (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n f,0⟩
      (NLARootFirstIndividualPencil.F p.n f) (NLARootFirstIndividualPencil.F p.n f) Ab 0 z)
    (away : ∀ j,¬(NLARootFirstIndividualPencil.B p.n f+
         ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n f).charpoly.IsRoot (nodes p.n s j))
    (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    let X:=matrix p.n s 120002
    let W:=matrix p.n s 120003
    let u:=readVector p.n f.memory (f.indices 110014)
    let v:=readVector p.n f.memory (f.indices 110015)
    let Q:=normalizedColumn (W.mulVec u) a
    let S:=normalizedRow (Matrix.vecMul v X) b
    (1/2≤‖Q‖ ∧ ‖Q‖≤1) → (1/2≤‖S‖ ∧ ‖S‖≤1) →
    ∃ D : SourceData p.n 1 1,
      D.B=NLARootFirstIndividualPencil.B p.n f+((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n f ∧
      D.eigenvals=nodes p.n s ∧ D.X₀=X ∧ D.W₀=W ∧ D.Q=Q ∧ D.S=S ∧
      D.F=scalarCore (((p.radius:ℂ)*z)*(a:ℂ)*(b:ℂ)) ∧ D.H=H p := by
  intro X W u v Q S qwin swin
  let Z:=(p.radius:ℂ)*z
  let B:=NLARootFirstIndividualPencil.B p.n f+Z • NLARootFirstIndividualPencil.F p.n f
  let r:=h.reference
  have g:=trial_geometry p h d normA ph
  obtain ⟨roots,fac⟩:=exists_charpoly_root_factorization B
  obtain ⟨_,gaps,dist⟩:=g.2.2.2 roots fac
  have simple : B.charpoly.Separable:=NLARootOldPoleInitialBounds.separable_of_discr_lower (by have:=p.order;omega)
    B (G0 p) (G0_positive p) g.2.2.1
  have diff (k j : Fin p.n) : roots k≠nodes p.n s j:=by
    intro eq
    apply away j
    change B.charpoly.IsRoot _
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [eq])
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ r.inverse.1 r.inverse.2 i
    _ _ d.row_lower d.row_upper d.col_lower d.col_upper
  have uu : ‖euclidean u‖≤1:=by dsimp only [u];rw [d.left];exact mk.1
  have vv : ‖euclidean v‖≤1:=by dsimp only [v];rw [d.right];exact mk.2.1
  have zr:=phase_radius_square p _ _ _ _ _ _ ph
  have z2 : ‖z‖≤2:=by nlinarith only [zr,sq_nonneg (‖z‖-1)]
  have tz : ‖Z‖≤1:=by
    change ‖(p.radius:ℂ)*z‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    have a0:=mul_le_mul_of_nonneg_left z2 p.radius_positive.le
    linarith only [a0,radius_small p,p.delta_half]
  let M:ℝ:=(2:ℝ)^basisExponent p.n p.L
  obtain ⟨xx,ww⟩:=selector_basis_size h
  change ‖X‖≤M at xx
  change ‖W‖≤M at ww
  have m1 : (1:ℝ)≤M:=one_le_pow₀ (by norm_num)
  have hh : 4*M*M≤H p:=original_core_envelope p
  have mh : M≤H p:=le_trans (by nlinarith only [m1,sq_nonneg (M-1)] : M≤4*M*M) hh
  have core:=coordinate_core_bound X W u v a b ha hb Z tz uu vv qwin.1 swin.1
  have cH : ‖scalarCore (Z*(a:ℂ)*(b:ℂ))‖≤H p:=core.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ww (by norm_num : (0:ℝ)≤4)) xx (norm_nonneg _) (by positivity : 0≤4*M)).trans hh)
  have bsrc : B=X*(diagonal (nodes p.n s)+Q*scalarCore (Z*(a:ℂ)*(b:ℂ))*Sᴴ)*W:=by
    dsimp only [B,NLARootFirstIndividualPencil.B]
    rw [old_matrix d _ d.current_B r.b_span]
    exact reference_matrix _ X W _ u v a b ha hb Z r.inverse.1 r.diagonalization
  have env:=NLARootSeedInitialEnvelope.dyadic_envelope p.n p.L p.delta p.order p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  have rank1 : 1≤p.n:=by have:=p.order;omega
  let D : SourceData p.n 1 1 := {
    B:=B, X₀:=X, W₀:=W, eigenvals:=nodes p.n s,
    μ:=roots, Q:=Q, S:=S, F:=scalarCore (Z*(a:ℂ)*(b:ℂ)), H:=H p,
    γR:=fun _=>‖Q‖^2, γL:=fun _=>‖S‖^2,
    dimension:=p.order, inverse:=r.inverse.2, matrix:=bsrc, factor:=fac, simple:=simple,
    matrixNorm:=g.2.1, referenceNorm:=r.node_norm, H_large:=env.1, dimension_H:=env.2.1,
    rightRank:=rank1, leftRank:=rank1, Q_norm:=qwin.2, S_norm:=swin.2, F_norm:=cH,
    X_norm:=xx.trans mh, W_norm:=ww.trans mh, gaps:=gaps, away:=diff, referenceDistances:=dist,
    rightGram:=singleton_gram Q, leftGram:=singleton_gram S,
    rightGramLower:=fun _=>by nlinarith only [qwin.1,sq_nonneg (‖Q‖-1/2)],
    leftGramLower:=fun _=>by nlinarith only [swin.1,sq_nonneg (‖S‖-1/2)] }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end NLARootTerminalContinuation
end
