module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetExpansionNormWork
public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLAResolventVectorAlgebra
def orientedPole (side:Bool) (z:ℂ):ℂ:=if side then star z else z
theorem source_quotient_of_actual_compact {n r s:ℕ} (D:SourceData n r s) (side:Bool) (z:ℂ)
    (j:Fin r) (l:Fin s) (P:ℝ) (a:MachineState)
    (comp:∀ k<numeratorWidth side r s,compactValue a side k=orientedAdjugateWord side D z j l k/(P:ℂ)) (i:Fin n):
    (∑ k∈Finset.range (numeratorWidth side r s),scaledNumeratorEntry side D i k*compactValue a side k)/
      (orientedPole side z-sourcePole side D i)=targetSourceCoordinate side D z j l P i:=by
  cases side
  · change (∑ k∈Finset.range r,scaledNumeratorEntry false D i k*compactValue a false k)/(z-D.eigenvals i)=_
    rw [←Fin.sum_univ_eq_sum_range (fun k=>scaledNumeratorEntry false D i k*compactValue a false k) r]
    apply Eq.trans _ (normalized_original_right D z j i P)
    congr 1;apply Finset.sum_congr rfl;intro k _
    rw [comp k.val k.isLt];simp [orientedAdjugateWord,scaledNumeratorEntry,rawNumeratorEntry,k.isLt]
  · change (∑ k∈Finset.range s,scaledNumeratorEntry true D i k*compactValue a true k)/(star z-star (D.eigenvals i))=_
    rw [←Fin.sum_univ_eq_sum_range (fun k=>scaledNumeratorEntry true D i k*compactValue a true k) s]
    apply Eq.trans _ (normalized_original_left D z l i P (actualLeftScale D))
    congr 1;apply Finset.sum_congr rfl;intro k _
    rw [comp k.val k.isLt];simp [orientedAdjugateWord,scaledNumeratorEntry,rawNumeratorEntry,actualLeftScale,k.isLt]
end NLARootBatch.Packed
end
