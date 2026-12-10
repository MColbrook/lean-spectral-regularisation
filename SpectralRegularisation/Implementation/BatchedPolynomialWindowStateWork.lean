module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowState
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowData

theorem pointers_transfer (L : Layout) (done row col : ℕ) (s t : MachineState)
    (hp : Pointers L done row col s)
    (hi : ∀ i, 12711 ≤ i → i ≤ 12718 → t.indices i=s.indices i) :
    Pointers L done row col t := by
  constructor
  · exact (hi 12711 (by omega) (by omega)).trans hp.counter
  · exact (hi 12712 (by omega) (by omega)).trans hp.rowCounter
  · exact (hi 12713 (by omega) (by omega)).trans hp.colCounter
  · exact (hi 12714 (by omega) (by omega)).trans hp.absoluteRow
  · exact (hi 12715 (by omega) (by omega)).trans hp.absoluteCol
  · exact (hi 12716 (by omega) (by omega)).trans hp.rowBase
  · exact (hi 12717 (by omega) (by omega)).trans hp.sourceCursor
  · exact (hi 12718 (by omega) (by omega)).trans hp.outputCursor

theorem cached_transfer (L : Layout) (done row col : ℕ) (s t : MachineState)
    (hc : Cached L done row col s)
    (hi : ∀ i, 12700 ≤ i → t.indices i=s.indices i) : Cached L done row col t := by
  refine ⟨params_transfer L s t hc.params (fun i h => hi i (paramSlot_lower i h)),?_⟩
  exact pointers_transfer L done row col s t hc.pointers (fun i hlo _ => hi i (by omega))

theorem cached_run (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) (args : List NLANaturalIndexCode.Assignment)
    (hw : ∀ a∈args, NLANaturalIndexCode.destination a < 12700) :
    Cached L done row col (NLANaturalIndexCode.run args s) := by
  apply cached_transfer L done row col s _ hc
  intro i hi
  apply NLANaturalIndexCode.run_index_outside
  intro a ha
  have hd := hw a ha
  omega

end NLABatchedPolynomialWindowState
