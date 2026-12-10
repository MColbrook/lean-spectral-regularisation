module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetInitialMeasurementBoundWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed NLARootBatch.MomentConstruction
theorem complete_atlas_price_mono (T n k r s p:ℕ){A B:ℕ}(le:A≤B):
    completeAtlasClock T n k r s A p≤completeAtlasClock T n k r s B p:=by
  have cmp:=source_atlas_price_mono_front T n k r s p le
  simp only [published_atlas_clock] at cmp
  omega
theorem measured_source_clock_mono (T n k p s r l:ℕ){A B:ℕ}(le:A≤B):
    measuredSourceClock T n k p s r l A≤measuredSourceClock T n k p s r l B:=by
  let m:=queryWidth T (max r l) s
  let add:=26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m
  have next:A+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m≤B+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m:=by omega
  have right:=complete_atlas_price_mono T n k r s p le
  have left:=complete_atlas_price_mono T n k l s p next
  unfold measuredSourceClock
  apply max_le_max_left
  dsimp only [m] at left
  omega
end NLARootBatch.LocalTarget
end
