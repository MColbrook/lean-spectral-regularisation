module

public import SpectralRegularisation.Implementation.RootIndividualRoundTrialSpectrumWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualSpectrumWork
public import SpectralRegularisation.Implementation.RootRepeatedPoleEnvelopeWork
public import SpectralRegularisation.Implementation.RootRepeatedCoreMarginWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open Polynomial NLAResolventTrueVectors NLARootFirstIndividualUpdate NLARootOldPoleOneColumn
open scoped Matrix.Norms.L2Operator BigOperators

/-- Build the one-column source for the physical trial at any accelerated individual round, using the construction of repeated_coordinate_data. -/
theorem round_coordinate_data {p : Parameters} {A base : CMatrix p.n} {b r f g : MachineState}
    {y : ℂ} {round k Ab : ℕ}
    (h : RoundObservation p A base round b r f) (flag : f.indices 114016=1) (acc : accelerated p)
    (frame : Frame b f) (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) (normA : ‖A‖≤1)
    (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (xx : ‖physicalX p.n b‖≤(2:ℝ)^repeatedBasisBits p.n p.L (oldGapExponent p))
    (ww : ‖physicalW p.n b‖≤(2:ℝ)^repeatedBasisBits p.n p.L (oldGapExponent p)) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let ref:=roundPencil h g
    let row:=readVector p.n g.memory (g.indices 110015)
    let Q:=normalizedColumn (ref.W.mulVec ref.u) a
    let S:=normalizedRow (Matrix.vecMul row ref.X) c
    PhaseChoice p x F F Ab (coefficient p x.E F) y →
    (1/2≤‖Q‖ ∧ ‖Q‖≤1) → (1/2≤‖S‖ ∧ ‖S‖≤1) →
    ∃ D : SourceData p.n 1 1,
      D.B=(phasePoint p x F F y).B ∧ D.eigenvals=physicalValues p.n b ∧ D.X₀=ref.X ∧ D.W₀=ref.W ∧
      D.Q=Q ∧ D.S=S ∧ D.F=scalarCore (((p.radius:ℂ)*y)*(a:ℂ)*(c:ℂ)) ∧ D.H=H p ∧
      D.γR=(fun _=>‖Q‖^2) ∧ D.γL=(fun _=>‖S‖^2) :=by
  intro F x ref row Q S phase qwin swin
  let Z:=(p.radius:ℂ)*y
  let B:=(phasePoint p x F F y).B
  obtain ⟨_,_,size,_,simple,roots,factor,_,_,gaps,away,dist⟩:=round_trial_spectrum h flag acc frame res wt normA phase
  have rank1 : 1≤p.n:=by have:=p.order;omega
  have order:=NLARootSeedTriangularSubstitutionDyadic.cover_dimension p.n p.L p.delta p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  have floor:=general_threshold_dyadic (physicalX p.n b) (physicalW p.n b) rank1 order xx ww
  have gapsOld (i j : Fin p.n): ‖roots i-physicalValues p.n b j‖⁻¹≤H p:=
    repeated_pole_envelope p _ _ floor (dist i j)
  have nd:=(frame.ports 0 (by decide)).trans h.dimension
  have cert:=NLARootRecurrentDirection.fitted_certificate nd frame h.live res wt
  have uu : ‖euclidean ref.u‖≤1:=cert.norm_left
  have vv : ‖euclidean row‖≤1:=cert.norm_right
  have zr:=phase_radius_square p _ _ _ _ _ _ phase
  have z2 : ‖y‖≤2:=by nlinarith only [zr,sq_nonneg (‖y‖-1)]
  have tz : ‖Z‖≤1:=by
    change ‖(p.radius:ℂ)*y‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
    linarith only [mul_le_mul_of_nonneg_left z2 p.radius_positive.le,radius_small p,p.delta_half]
  let M:ℝ:=(2:ℝ)^repeatedBasisBits p.n p.L (oldGapExponent p)
  change ‖ref.X‖≤M at xx
  change ‖ref.W‖≤M at ww
  have m1 : (1:ℝ)≤M:=one_le_pow₀ (by norm_num)
  have hh : 4*M*M≤H p:=repeated_adjusted_core p
  have mh : M≤H p:=le_trans (by nlinarith only [m1,sq_nonneg (M-1)] : M≤4*M*M) hh
  have core:=coordinate_core_bound ref.X ref.W ref.u row a c ha hc Z tz uu vv qwin.1 swin.1
  have cH : ‖scalarCore (Z*(a:ℂ)*(c:ℂ))‖≤H p:=core.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ww (by norm_num : (0:ℝ)≤4)) xx (norm_nonneg _) (by positivity : 0≤4*M)).trans hh)
  have bsrc : B=ref.X*(diagonal ref.eigenvals+Q*scalarCore (Z*(a:ℂ)*(c:ℂ))*Sᴴ)*ref.W:=
    reference_matrix ref.B ref.X ref.W ref.eigenvals ref.u row a c ha hc Z ref.hXW ref.hB
  have env:=NLARootSeedInitialEnvelope.dyadic_envelope p.n p.L p.delta p.order p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  have oldnorm:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ h.left_inverse
    h.diagonalization h.ledger.norm
  let D : SourceData p.n 1 1 := {
    B:=B, X₀:=ref.X, W₀:=ref.W, eigenvals:=ref.eigenvals,
    μ:=roots, Q:=Q, S:=S, F:=scalarCore (Z*(a:ℂ)*(c:ℂ)), H:=H p,
    γR:=fun _=>‖Q‖^2, γL:=fun _=>‖S‖^2,
    dimension:=p.order, inverse:=ref.hWX, matrix:=bsrc, factor:=factor, simple:=simple,
    matrixNorm:=size.le, referenceNorm:=oldnorm, H_large:=env.1, dimension_H:=env.2.1,
    rightRank:=rank1, leftRank:=rank1, Q_norm:=qwin.2, S_norm:=swin.2, F_norm:=cH,
    X_norm:=xx.trans mh, W_norm:=ww.trans mh, gaps:=gaps, away:=away, referenceDistances:=gapsOld,
    rightGram:=singleton_gram Q, leftGram:=singleton_gram S,
    rightGramLower:=fun _=>by nlinarith only [qwin.1,sq_nonneg (‖Q‖-1/2)],
    leftGramLower:=fun _=>by nlinarith only [swin.1,sq_nonneg (‖S‖-1/2)] }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end NLARootIndividualReference
end
