module

public import SpectralRegularisation.Implementation.RootBatchReferenceBoundedPreparedSideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapAllocationWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryReserveWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction
theorem initial_spatial_added_bound (T k:ℕ):
    2*directoryWordCount T k+2*(staticCacheAdded k 1 T+queryAdded k 1 T)≤50000*(T+1)*(k+1)^2:=by
  have heap:= (padded_leaf_count k).2
  have v:levelStorageWords k≤10*(k+1):=by unfold levelStorageWords;omega
  have w: (T+1)*levelStorageWords k≤(T+1)*(10*(k+1)):=Nat.mul_le_mul_left _ v
  unfold directoryWordCount staticCacheAdded queryAdded pathSize
  calc
    _ ≤ 2*(12*((T+1)*k))+2*((2*(k*1)+2*k+k*(2*(T+1))+(T+1)*(10*(k+1))+(T+1)*(3*(k*k)+19686*k))+
        (2*(k*1)+2*k+k*(2*(T+1))+(T+1)*(10*(k+1))+(k+1))):=by omega
    _ ≤ _:=by ring_nf;omega
end NLARootBatch.MomentGeometry
end
