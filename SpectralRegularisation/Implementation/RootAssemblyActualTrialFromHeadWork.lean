module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSourceWork
public import SpectralRegularisation.Implementation.RootBatchHeadReferenceMemoryWork
public import SpectralRegularisation.Implementation.RootBatchFastCofactorSourceABIWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootIndividualReference
  NLARootBatch.ExactHead NLARootBatch.Pairing NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventStoredSourceData
/-- On the accepted cofactor-query output the only additional matrix address needed
for the final reconstruction is the original retained reference itself. -/
theorem source_from_physical_head {n r l d F G:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z}
    {levels:Fin n→ℕ} {R:Bool→CMatrix n} {a:MachineState}
    (live:HeadMemory D z pick levels R d F G a) (args:CallSource D z a)
    (base:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a) : OrdinarySource D a := by
  refine ⟨live.dim,live.numer.right_rank,live.numer.left_rank,base,?_,?_,?_,?_,?_⟩
  · exact ⟨(Nat.le_add_right _ _).trans (live.source.right.trans live.source.live),live.source.physical_right⟩
  · exact ⟨live.source.left.trans live.source.live,live.source.physical_left⟩
  · exact ⟨live.numer.right_span.trans live.bound,live.numer.q⟩
  · refine ⟨by simpa only [Nat.mul_assoc] using args.f,?_⟩
    ext i j
    exact F_word D _ _ _ _ _ args.words i j
  · exact ⟨live.numer.left_span.trans live.bound,live.numer.left⟩
end NLARootBatch.ActualTrial
end
