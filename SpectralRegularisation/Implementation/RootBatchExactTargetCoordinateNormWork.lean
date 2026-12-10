module

public import SpectralRegularisation.Implementation.RootBatchExactHeadActualQueriesWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadSourceGeneratorWork
public import SpectralRegularisation.Implementation.RootBatchOriginalTargetGroupIntegrandWork
public import SpectralRegularisation.Implementation.RootAssemblyQRActualVectorGuaranteesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLAResolventVectorAlgebra
open scoped Matrix.Norms.L2Operator
def physicalCoordinates {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (lv:Fin n→ℕ) (side:Bool) (j:Fin n):
    EuclideanSpace ℂ (Fin n):=WithLp.toLp 2 (fun i=>coordinates (sortedPoles D lv side) (orientedNodes side z) (sortedSource D lv side)
      (selectedCoordinates D z pick side) i j)
theorem unscaled_target_coordinate {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (lv:Fin n→ℕ)
    (side:Bool) (i j:Fin n):
    physicalCoordinates D z pick lv side j i=targetSourceCoordinate side D (z j) (pick.rc j) (pick.lr j) 1 (sortedPermutation lv i):=by
  let e:=sortedPermutation lv
  cases side
  · change (∑ k:Fin r,scaledNumeratorEntry false D (e i) k.val*(rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (pick.rc j))/(z j-D.eigenvals (e i))=_
    simpa [targetSourceCoordinate,scaledNumeratorEntry,rawNumeratorEntry] using normalized_original_right D (z j) (pick.rc j) (e i) 1
  · change (∑ k:Fin l,scaledNumeratorEntry true D (e i) k.val*star ((leftSmall D.eigenvals (z j) D.Q D.F D.S).adjugate (pick.lr j) k))/(star (z j)-star (D.eigenvals (e i)))=_
    simpa [targetSourceCoordinate,scaledNumeratorEntry,rawNumeratorEntry,actualLeftScale] using
      normalized_original_left D (z j) (pick.lr j) (e i) 1 (actualLeftScale D)
theorem physical_coordinate_source_norm {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z)
    (lv:Fin n→ℕ) (side:Bool) (j:Fin n):
    ‖columnMap (observedBasisMatrix side D.X₀ D.W₀ lv) (physicalCoordinates D z pick lv side j)‖=
      actualTargetNorm D (z j) (pick.rc j) (pick.lr j) side:=by
  rw [←synthesize_columns]
  have col(i:Fin n):(WithLp.toLp 2 (fun k=>(observedBasisMatrix side D.X₀ D.W₀ lv) k i):EuclideanSpace ℂ (Fin n))=
    observedSource side D.X₀ D.W₀ (sortedPermutation lv i):=rfl
  simp_rw [col,unscaled_target_coordinate]
  simpa only [div_one] using physical_target_expansion side D (z j) (pick.rc j) (pick.lr j) 1 (by norm_num) (sortedPermutation lv)
end NLARootBatch.ExactHead
end
