module

public import SpectralRegularisation.Implementation.RootBatchReferenceFineAtlasLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeatureBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction
theorem active_rep_distance {k T h:ℕ} {x:Fin k→ℂ} {z:ℂ} (i:Fin k) (rad:∀v,‖x v‖≤2) (target:‖z‖≤2)
    (active:sortedRankCell x h i∈acceptedKeys x z T h):
    ‖z-cellCenter (cellWidth h) (sortedRankCell x h i)‖≤19*cellWidth h:=
  (selected_cell_location target (rad _) ((accepted_key_iff x z T h (spatialPermutation x h i)).mp active)).2
theorem coactive_window_row {n d p floor rec top T h g:ℕ} {x:Fin (n-d)→ℂ} {R:ℕ→ℕ→ℂ} {mem:ℕ→ℝ}
    {i j:Fin (n-d)} (w:PublishedWindow p floor rec top x h i R mem) (z:ℂ) (rad:∀v,‖x v‖≤2)
    (target:‖z‖≤2)(order:h≤g)(coarse:sortedRankCell x h i∈acceptedKeys x z T h)
    (fine:sortedRankCell x g j∈acceptedKeys x z T g):spatialPermutation x g j∈w.rows:=by
  apply (w.rowKeys _).mpr
  exact common_target_neighbors (cell_width_positive h) (cell_width_positive g) (width_antitone order)
    z (x (spatialPermutation x g j)) _ _ (active_rep_distance i rad target coarse) (active_rep_distance j rad target fine)
    (source_inside_disk _ _ (cell_width_positive g))
theorem unresolved_window_row {n d p floor rec top T h:ℕ} {x:Fin (n-d)→ℂ} {R:ℕ→ℕ→ℂ} {mem:ℕ→ℝ}
    {i j:Fin (n-d)} (w:PublishedWindow p floor rec top x h i R mem) (z:ℂ) (rad:∀v,‖x v‖≤2)
    (target:‖z‖≤2)(order:h≤T)(coarse:sortedRankCell x h i∈acceptedKeys x z T h)
    (unresolved:firstFar z (x j) T=none):j∈w.rows:=by
  have near:=le_of_not_gt ((first_far_none z (x j) T).mp unresolved T le_rfl)
  change ‖z-cellCenter (cellWidth T) (sourceKey (cellWidth T) (x j))‖≤8*cellWidth T at near
  have positive:=cell_width_positive T
  apply (w.rowKeys j).mpr
  exact common_target_neighbors (cell_width_positive h) positive (width_antitone order) z (x j) _ _
    (active_rep_distance i rad target coarse) (by linarith : ‖z-cellCenter (cellWidth T) (sourceKey (cellWidth T) (x j))‖≤19*cellWidth T)
    (source_inside_disk _ _ positive)
end NLARootBatch.MomentGeometry
end
