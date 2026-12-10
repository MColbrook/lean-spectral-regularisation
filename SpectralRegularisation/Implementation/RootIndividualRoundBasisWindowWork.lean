module

public import SpectralRegularisation.Implementation.RootActualRepeatedCoordinateBoundsWork
public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootIndividualGuardedBasisWindowWork
public import SpectralRegularisation.Implementation.RootRepeatedPoleEnvelopeWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualSpectrumWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootRecurrentSelector NLAIndividualAllocatedDirectionsExecution NLAIndividualCoordinateAdjustment
  NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

/-- sharp_coordinates_of_installed for the reference retained at an arbitrary iteration. -/
theorem round_sharp_coordinates {p : Parameters} {A base : CMatrix p.n} {b r f : MachineState} {round : ℕ}
    (h : RoundObservation p A base round b r f) (norms : InstalledNorms p b) :
    ‖physicalX p.n b‖≤(p.n:ℝ) ∧ ‖physicalW p.n b‖≤(p.n:ℝ)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n)) ∧
    ((2:ℝ)^repeatedFloorBits p.n p.L (oldGapExponent p))⁻¹≤threshold (physicalX p.n b) (physicalW p.n b) :=by
  let m:=h
  have inv:=normalized_inverse_norm p _ _ _ _ m.left_inverse m.diagonalization m.injective
    h.ledger.norm (terminal_ledger_window h.seed h.ledger).2.2.2.1.le (fun i=>(norms.columns i).1)
  have x : ‖physicalX p.n b‖≤(p.n:ℝ):=by
    apply (operator_le_frob _).trans
    unfold NLARootLocalStagePotential.frob
    change Real.sqrt (DeterministicSpectralRegularisation.frobeniusSquared (physicalX p.n b))≤(p.n:ℝ)
    simpa only [mul_one] using NLASourceDiagonalisationAccuracy.frobenius_le_dimension_mul_columns
      (by have:=p.order;omega : 1≤p.n) (physicalX p.n b) 1 (by norm_num) (fun i=>(norms.columns i).2)
  exact ⟨x,inv,repeated_actual_threshold p _ _ x inv⟩
end NLARootIndividualReference
end
