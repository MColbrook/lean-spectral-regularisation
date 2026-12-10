module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredHeadTailScalarWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLiveTargetSlotWordsWork
public import SpectralRegularisation.Implementation.RootBatchSourceSpecificQRNormWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootBatch.ExactHead NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLARootBatch.Packed NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather
open scoped BigOperators
theorem same_selected_cofactor {n r l:ℕ} (D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(side:Bool):
    originalCofactorMatrix side D z pick=selectedCoordinates D z pick side:=by
  cases side <;> ext i j
  · have fit:i.val<r:=i.isLt
    simp [originalCofactorMatrix,selectedCoordinates,orientedAdjugateWord,actualRightC,fit] <;> rfl
  · have fit:i.val<l:=i.isLt
    simp [originalCofactorMatrix,selectedCoordinates,orientedAdjugateWord,actualLeftC,fit] <;> rfl
theorem factored_low_coordinates {n d r l k:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(lv:Fin n→ℕ)(side:Bool)
    (U:Matrix (Fin (n-d)) (Fin k) ℂ)(H:Matrix (Fin k) (Fin (numeratorWidth side r l)) ℂ)(C:Matrix (Fin k) (Fin n) ℂ)
    (factor:lowNumerator D lv side d=U*H)(targets:C=H*originalCofactorMatrix side D z pick)
    (j:Fin n)(i:Fin (n-d)):
    lowCoordinate (fun t=>sortedPoles D lv side (lowSortedIndex d t)) U (fun a=>C a j) (orientedNodes side z j) i=
      physicalCoordinates D z pick lv side j (lowSortedIndex d i):=by
  let M:=originalCofactorMatrix side D z pick
  have id:(U*C)=(lowNumerator D lv side d)*M:=by rw [targets,factor,Matrix.mul_assoc]
  have same:((lowNumerator D lv side d)*M) i j=(NLARootBatch.ExactHead.sortedSource D lv side*selectedCoordinates D z pick side) (lowSortedIndex d i) j:=by
    dsimp only [M]
    rw [same_selected_cofactor]
    rfl
  change (U*C) i j/((orientedNodes side z j)-(sortedPoles D lv side (lowSortedIndex d i)))=_
  rw [id,same];rfl
end NLARootBatch.MomentGeometry
end
