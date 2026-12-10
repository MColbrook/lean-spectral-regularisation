module

public import SpectralRegularisation.Implementation.RootAssemblyRResidentLocationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem PlaneLocations.fresh {base top d m : ℕ} {column bias : Bool → ℕ} {f : MachineState}
    (h : PlaneLocations top d m column bias f) (le : base≤top) :
    base≤f.indices 31 ∧ ∀ side, base≤f.indices (column side) ∧ base≤f.indices (bias side) := by
  constructor
  · rw [h.frontier];omega
  · intro side
    cases side
    · rw [h.realColumn,h.realBias];omega
    · rw [h.imagColumn,h.imagBias];omega

theorem resident_locations_fresh {a f : MachineState} {start d m : ℕ}
    (h : PlaneLocations (a.indices 31+2*start+2*(d*m)) d m nextColumn nextBias f) :
    a.indices 31≤f.indices 31 ∧ ∀ side, a.indices 31≤f.indices (nextColumn side) ∧
      a.indices 31≤f.indices (nextBias side) := h.fresh (by omega)
end NLARootBatch.Packed
end
