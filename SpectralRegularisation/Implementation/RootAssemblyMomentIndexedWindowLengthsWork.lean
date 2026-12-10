module

public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexedSpatialWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCapacityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation
def spatialKeys {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(i:Fin k):GridKey:=sourceKey (cellWidth h) (x i)
def canonicalRows {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(j:Fin k):ℕ:=
  (neighborhoodSources 40 (spatialKeys x h) (sortedRankCell x h j)).card
def canonicalCols {k:ℕ}(x:Fin k→ℂ)(h:ℕ)(j:Fin k):ℕ:=
  (Finset.univ.filter (fun i=>spatialKeys x h i=sortedRankCell x h j)).card

theorem indexed_window_lengths {k h:ℕ}{x:Fin k→ℂ}{j:Fin k}{s:MachineState}(w:IndexedWindow x h j s):
    w.rows.length=canonicalRows x h j ∧ w.cols.length=canonicalCols x h j:=by
  classical
  have rows:w.rows.toFinset=neighborhoodSources 40 (spatialKeys x h) (sortedRankCell x h j):=by
    ext i;simp only [List.mem_toFinset,neighborhoodSources,Finset.mem_filter,Finset.mem_univ,true_and];exact w.rowKeys i
  have cols:w.cols.toFinset=Finset.univ.filter (fun i=>spatialKeys x h i=sortedRankCell x h j):=by
    ext i;simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and];exact w.colKeys i
  exact ⟨(List.toFinset_card_of_nodup w.rowUnique).symm.trans (congrArg Finset.card rows),
    (List.toFinset_card_of_nodup w.colUnique).symm.trans (congrArg Finset.card cols)⟩
end NLARootBatch.MomentConstruction
end
