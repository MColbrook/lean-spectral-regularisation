module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishCurrentAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
theorem source_atlas_price_mono_front (T n k r s p:ℕ){A B:ℕ}(front:A≤B):
    sourceAtlasPrice T n k r s A p≤sourceAtlasPrice T n k r s B p:=by
  have log₁:Nat.clog 2 (A+1)≤Nat.clog 2 (B+1):=Nat.clog_mono_right 2 (Nat.add_le_add_right front 1)
  have last:productSlabEnd (A+featureSlabSize T k (r*s)) k (r*s) (T+1)+1≤
      productSlabEnd (B+featureSlabSize T k (r*s)) k (r*s) (T+1)+1:=by unfold productSlabEnd;omega
  have log₂:=Nat.clog_mono_right 2 last
  unfold sourceAtlasPrice taylorSetupClock featureLevelFee pricedProductLevel ticketRowRate
  gcongr <;> first | exact log₁ | exact log₂
end NLARootBatch.LocalTarget
end
