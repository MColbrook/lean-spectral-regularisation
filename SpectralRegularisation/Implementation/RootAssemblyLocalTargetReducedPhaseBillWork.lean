module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetInitialMeasurementBoundWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEmbeddingClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed NLARootBatch.MomentConstruction

theorem measured_source_clock_reduced (T n k prec s r l B : ℕ) (hn : 1 ≤ n) :
    let m:=queryWidth T (max r l) s
    let mid:=B+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m
    measuredSourceClock T n k prec s r l B ≤
      completeAtlasClock T n k r s B prec + completeAtlasClock T n k l s mid prec + 3*(2029*n*m^2) := by
  intro m mid
  have hm:1≤m:=by dsimp only [m,queryWidth];omega
  have zp:=zero_embedding_and_overhead n m hn hm
  have pos:=positive_embedding_and_overhead n m hn hm
  have twice:4058*n*m^2=2*(2029*n*m^2):=by ring
  change max (32*n+2*configuredPrice n 1+100) (completeAtlasClock T n k r s B prec + completeAtlasClock T n k l s mid prec +4058*n*m^2+2*configuredPrice n m+417) ≤ _
  rw [twice]
  exact max_le (by omega) (by omega)
end NLARootBatch.LocalTarget
end
