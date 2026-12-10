module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetOriginalMomentSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAtlasPriceMonotoneWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedSizeWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPublishedClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed NLARootBatch.MomentConstruction
def measuredSourceClock (T n k prec s r l B:ℕ):ℕ:=
  let M:=max r l
  let m:=queryWidth T M s
  let mid:=B+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m
  max (32*n+2*configuredPrice n 1+100)
    (completeAtlasClock T n k r s B prec+completeAtlasClock T n k l s mid prec+
       4058*n*m^2+2*configuredPrice n m+417)
theorem measurement_bounds_in_initial_state {T n k p s r l B F t:ℕ}
    (h:localMeasurementBound T n k p s (max r l) r l B F t):
    t≤measuredSourceClock T n k p s r l B ∧ F≤B+measuredSourceAllocation n k T s (max r l):=by
  dsimp only [localMeasurementBound] at h
  rcases h with ⟨zero,time,last⟩|⟨positive,right,left,rcap,lcap,last,time⟩
  · exact ⟨time.trans (Nat.le_max_left _ _),by rw [zero,last];exact zero_full_allocation _ _ _ _ _⟩
  · have mono:=source_atlas_price_mono_front T n k l s p rcap
    have bill:t≤measuredSourceClock T n k p s r l B:=by
      apply le_trans _ (Nat.le_max_right _ _)
      rw [published_atlas_clock] at mono
      simp only [published_atlas_clock] at time mono
      change t≤completeAtlasClock T n k r s B p+completeAtlasClock T n k l s
        (B+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T (queryWidth T (max r l) s)) p+
        4058*n*(queryWidth T (max r l) s)^2+2*configuredPrice n (queryWidth T (max r l) s)+417
      omega
    exact ⟨bill,positive_full_allocation (Nat.le_max_left r l) (Nat.le_max_right r l) rcap lcap last⟩
end NLARootBatch.LocalTarget
end
