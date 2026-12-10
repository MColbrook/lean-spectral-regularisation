module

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

theorem sharp_coordinates_of_installed {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (norms : InstalledNorms p b) :
    ‖physicalX p.n b‖≤(p.n:ℝ) ∧ ‖physicalW p.n b‖≤(p.n:ℝ)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n)) ∧
    ((2:ℝ)^repeatedFloorBits p.n p.L (oldGapExponent p))⁻¹≤threshold (physicalX p.n b) (physicalW p.n b) :=by
  let m:=h.installed.1
  have inv:=normalized_inverse_norm p _ _ _ _ m.left_inverse m.diagonalization m.injective
    h.installed.2.2.2.1.le h.discr.le (fun i=>(norms.columns i).1)
  have x : ‖physicalX p.n b‖≤(p.n:ℝ):=by
    apply (operator_le_frob _).trans
    unfold NLARootLocalStagePotential.frob
    change Real.sqrt (DeterministicSpectralRegularisation.frobeniusSquared (physicalX p.n b))≤(p.n:ℝ)
    simpa only [mul_one] using NLASourceDiagonalisationAccuracy.frobenius_le_dimension_mul_columns
      (by have:=p.order;omega : 1≤p.n) (physicalX p.n b) 1 (by norm_num) (fun i=>(norms.columns i).2)
  exact ⟨x,inv,repeated_actual_threshold p _ _ x inv⟩
end NLARootIndividualReference
end
