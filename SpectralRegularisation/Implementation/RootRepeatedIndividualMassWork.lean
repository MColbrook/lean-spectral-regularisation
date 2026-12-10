module

public import SpectralRegularisation.Implementation.RootRepeatedIndividualWeightWindowWork
public import SpectralRegularisation.Implementation.RootSecondSelectedDirectionsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLARootRecurrentSelector NLAIndividualAllocatedDirectionsExecution
open scoped Matrix.Norms.L2Operator BigOperators

/-- The positive-mass and dyadic-window hypotheses in the individual gain
lemma follow from the actual second dispatch and its weights. -/
theorem repeated_mass_and_window {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (flag : f.indices 114016=1) :
    r.indices 114004 < badCount r ∧ p.n ≤ ∑ i : Fin p.n, weight r i ∧
    ∀ i : Fin p.n,0<weight r i → (2:ℝ)^weight r i ≤
      p.radius*‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
      ((2:ℝ)^16*(p.n:ℝ)*NLASpectralBounds.nearestGap (physicalValues p.n b) i) := by
  have dec:=h.output.decision
  rw [flag] at dec
  by_cases stopped : badCount r≤r.indices 114004
  · simp [stopped] at dec
  · rw [if_neg stopped] at dec
    have mass : r.indices 0≤totalWeight r:=by by_contra no;simp [no] at dec
    rw [h.dimension,NLARootFirstIndividualGain.sum_weights r p.n h.dimension] at mass
    exact ⟨Nat.lt_of_not_ge stopped,mass,repeated_weight_window h⟩
end NLARootIndividualReference
end
