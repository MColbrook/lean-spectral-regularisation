module

public import SpectralRegularisation.Implementation.RootTerminalLoopTrialLedgerWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentNumericalWindowWork
public import SpectralRegularisation.Implementation.RootRecurrentCoreEnvelopeWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentOldDistanceWork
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

open NLARootRecurrentSelector NLARootInstalledArrayViews
theorem loop_reference_source (p : Parameters) {A0 base trial proxy : CMatrix p.n} {stepIndex : ℕ}
            {b0 s f : MachineState} {i : Fin p.n} {Ab : ℕ} {z c : ℂ}
            (seed : TerminalSeed p A0 base) (ledger : TerminalLedger p base stepIndex ⟨physicalB p.n b0,physicalE p.n b0⟩)
            (mat : Materialized p trial proxy b0) (spans : NLARootReferenceContinuation.StoredSpans p.n b0.indices)
            (storedNorms : InstalledNorms p b0) (frame : Frame b0 s) (d : Directions p.n s f i)
            (ph : PhaseChoice p ⟨NLARootFirstIndividualPencil.B p.n f,physicalE p.n b0⟩
      (NLARootFirstIndividualPencil.F p.n f) (NLARootFirstIndividualPencil.F p.n f) Ab c z)
    (gain : potential p ⟨NLARootFirstIndividualPencil.B p.n f,physicalE p.n b0⟩+1≤
      potential p (phasePoint p ⟨NLARootFirstIndividualPencil.B p.n f,physicalE p.n b0⟩
        (NLARootFirstIndividualPencil.F p.n f) (NLARootFirstIndividualPencil.F p.n f) z))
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
  have window:=loop_numeric_window seed ledger mat spans storedNorms frame
  let r:=loop_basis seed ledger mat spans frame
  obtain ⟨_,close,nb,disc,simple⟩:=terminal_ledger_window seed (loop_trial_ledger seed ledger mat spans frame d ph gain)
  change B.charpoly.Separable at simple
  change ‖B‖<2 at nb
  change G0 p<‖B.charpoly.discr‖ at disc
  obtain ⟨roots,fac⟩:=exists_charpoly_root_factorization B
  obtain ⟨inside,_⟩:=discriminant_gap_window p B roots fac nb.le disc.le
  have gaps:=NLARootOldPoleReferenceDistance.initial_root_gap_bounds p.delta p.order p.level_positive
    p.delta_positive p.level_cover B roots fac nb.le disc.le
  obtain ⟨ww0,_,oldGap⟩:=loop_spectral_bounds seed ledger mat storedNorms
  obtain ⟨_,_,xe,we,le⟩:=read_after_selector frame spans
  have xval : X=physicalX p.n b0:=(matrix_words s (s.indices 120002) p.n).trans xe
  have wval : W=physicalW p.n b0:=(matrix_words s (s.indices 120003) p.n).trans we
  have lv : nodes p.n s=physicalValues p.n b0:=le
  have oldg (i j : Fin p.n) (ne : i≠j) : ((2:ℝ)^(referenceGapBits p))⁻¹≤‖nodes p.n s i-nodes p.n s j‖:=by rw [lv];exact oldGap i j ne
  have dist:=NLARootTerminalPhase.recurrent_inverse_old_distance p r d (by positivity) oldg ph.radius.1 roots fac inside window
  have diff (k j : Fin p.n) : roots k≠nodes p.n s j:=by
    intro eq
    apply away j
    change B.charpoly.IsRoot _
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [eq])
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ r.xw r.wx i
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
  let M:ℝ:=(2:ℝ)^(referenceInverseBits p)
  have wbound : ‖W‖≤M:=wval ▸ ww0
  have xc : ∀ i,‖NLAMatrixVectorNormBridge.columnMatrix X i‖≤1:=by intro i;rw [xval];exact (storedNorms.columns i).2
  obtain ⟨xx,ww,hh⟩:=corrected_reference_envelope p X W wbound xc
  have m1 : (1:ℝ)≤M:=one_le_pow₀ (by norm_num)
  have mh : M≤H p:=le_trans (by nlinarith only [m1,sq_nonneg (M-1)] : M≤4*M*M) hh
  have core:=coordinate_core_bound X W u v a b ha hb Z tz uu vv qwin.1 swin.1
  have cH : ‖scalarCore (Z*(a:ℂ)*(b:ℂ))‖≤H p:=core.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ww (by norm_num : (0:ℝ)≤4)) xx (norm_nonneg _) (by positivity : 0≤4*M)).trans hh)
  have bsrc : B=X*(diagonal (nodes p.n s)+Q*scalarCore (Z*(a:ℂ)*(b:ℂ))*Sᴴ)*W:=by
    dsimp only [B,NLARootFirstIndividualPencil.B]
    rw [old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using r.live.current)]
    exact reference_matrix _ X W _ u v a b ha hb Z r.xw r.diag
  have env:=NLARootSeedInitialEnvelope.dyadic_envelope p.n p.L p.delta p.order p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  have rank1 : 1≤p.n:=by have:=p.order;omega
  let D : SourceData p.n 1 1 := {
    B:=B, X₀:=X, W₀:=W, eigenvals:=nodes p.n s,
    μ:=roots, Q:=Q, S:=S, F:=scalarCore (Z*(a:ℂ)*(b:ℂ)), H:=H p,
    γR:=fun _=>‖Q‖^2, γL:=fun _=>‖S‖^2,
    dimension:=p.order, inverse:=r.wx, matrix:=bsrc, factor:=fac, simple:=simple,
    matrixNorm:=nb.le, referenceNorm:=r.node_norm, H_large:=env.1, dimension_H:=env.2.1,
    rightRank:=rank1, leftRank:=rank1, Q_norm:=qwin.2, S_norm:=swin.2, F_norm:=cH,
    X_norm:=xx.trans mh, W_norm:=ww.trans mh, gaps:=gaps, away:=diff, referenceDistances:=dist,
    rightGram:=singleton_gram Q, leftGram:=singleton_gram S,
    rightGramLower:=fun _=>by nlinarith only [qwin.1,sq_nonneg (‖Q‖-1/2)],
    leftGramLower:=fun _=>by nlinarith only [swin.1,sq_nonneg (‖S‖-1/2)] }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms loop_reference_source
end NLARootTerminalContinuation
end
