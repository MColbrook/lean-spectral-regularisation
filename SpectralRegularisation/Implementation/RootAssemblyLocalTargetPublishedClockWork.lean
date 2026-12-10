module

public import SpectralRegularisation.Implementation.RootBatchAtlasClockEnvelopeWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishCurrentAtlasWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry
theorem published_atlas_clock (T n k r s B p:ℕ):
    sourceAtlasPrice T n k r s B p=completeAtlasClock T n k r s B p+5:=rfl
theorem restored_side_clock (T n k r s B p m:ℕ):
    sourceAtlasPrice T n k r s B p+169+2029*n*m^2=
      completeAtlasClock T n k r s B p+174+2029*n*m^2:=by rw [published_atlas_clock]
end NLARootBatch.LocalTarget
end
