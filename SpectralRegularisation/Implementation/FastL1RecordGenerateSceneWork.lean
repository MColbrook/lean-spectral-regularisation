module

public import SpectralRegularisation.Implementation.FastL1SortedSceneWork
public import SpectralRegularisation.Implementation.FastL1RecordGenerateMathWork

@[expose] public section

/-! The scene used by physical tree construction/insertion follows from
the exact generated records and Mathlib's ordinary mergeSort. The actual
record sorter has already been checked to return precisely this list. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateScene
open NLAFastL1Record NLAFastL1TreeNodes NLAFastL1TreeInsertMetadata
  NLAFastL1RecordGenerateMath NLAFastL1SortedScene

theorem generated_sorted_scene (xOrder : Bool) (n source : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ) :
    let make:=makeRecord xOrder memory source sx sy
    let xs:=((List.range n).map make).mergeSort (fun u v=>decide (u ≤ v))
    ∃ labels : ℕ → ℕ,Scene xs labels ∧ xs.length=n ∧
      (∀ g,g<xs.length → labels g<n ∧ xs.getD g defaultRecord=make (labels g)) ∧
      (∀ j,j<n → ∃ g,g<xs.length ∧ labels g=j ∧ xs.getD g defaultRecord=make j) := by
  dsimp only
  exact exists_original_label_scene n (makeRecord xOrder memory source sx sy) _
    (fun i _=>makeRecord_label xOrder memory source sx sy i)
    (List.mergeSort_perm _ _) (List.pairwise_mergeSort' (· ≤ ·) _)

end NLAFastL1RecordGenerateScene
end
