module

public import SpectralRegularisation.Implementation.RootPhaseMultiplierSharpWork
public import SpectralRegularisation.Implementation.RootPhaseFrobeniusTraceWork
public import SpectralRegularisation.Implementation.RootIndividualRoundTrialGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector
  NLADegreeOneStationaryCount NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem individual_amplitude_bound {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b r f g : MachineState}
    (h : RoundObservation p A base j b r f) {k : ℕ}
    (res : NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k)
    (wt : ∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
      (NLAIndividualReferenceSelector.weight r i.val:ℝ)) :
    let F:=NLARootRecurrentPenalty.adjusted p.n g
    let c:=coefficient p (physicalE p.n b) F
    ‖c‖≤32*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) ∧
      ∀ Ab : ℕ, (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c →
      (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
  intro F c
  let D:=roundPencil h g
  have nd:=(h.frame.ports 0 (by decide)).trans h.dimension
  have cert:=NLARootRecurrentDirection.fitted_certificate nd h.frame h.live res wt
  have leu : ‖euclidean D.u‖≤1:=cert.norm_left
  have lev : ‖euclidean D.v‖≤1:=(euclidean_star_norm _).le.trans cert.norm_right
  have outer : F=outerProduct D.u D.v:=round_adjusted_fitted h g
  have cap : frobeniusSquared F≤1 := by rw [outer]; exact outer_frobenius_cap D.u D.v leu lev
  have f1 : frob F≤1 := by unfold frob; exact (Real.sqrt_le_one).2 cap
  have proxy:=(terminal_ledger_window h.seed h.ledger).1
  have eδ : frob (physicalE p.n b)≤p.delta := by linarith only [proxy,p.delta_positive]
  have pairBound := trace_le_frobenius_product (physicalE p.n b) F
  have tr : ‖Matrix.trace ((physicalE p.n b)ᴴ*F)‖≤p.delta := by
    simpa only [mul_one] using pairBound.trans (mul_le_mul eδ f1 (Real.sqrt_nonneg _) p.delta_positive.le)
  have nonneg : 0≤2*nu p*p.radius := mul_nonneg (mul_nonneg (by norm_num) (nu_positive p).le) p.radius_positive.le
  have coeff : ‖c‖≤32*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
    change ‖coefficient p (physicalE p.n b) F‖≤_
    rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonneg]
    exact (mul_le_mul_of_nonneg_left tr nonneg).trans (phase_multiplier_sharp p)
  refine ⟨coeff,?_⟩
  intro Ab ab
  unfold NLADyadicWeightBudget.coordinateBudget at ab
  linarith only [ab,Complex.abs_re_le_norm c,Complex.abs_im_le_norm c,coeff]

end NLARootIndividualReference
end
