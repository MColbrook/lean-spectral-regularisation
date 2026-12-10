module

public import SpectralRegularisation.Implementation.RootBatchActualCountSelectsCofactorSourcesWork
public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAlgebra
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ReferenceTransport

def originalCofactorMatrix {n r l:ℕ} (side:Bool) (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z):
    Matrix (Fin (numeratorWidth side r l)) (Fin n) ℂ:=fun k i=>orientedAdjugateWord side D (z i) (pick.rc i) (pick.lr i) k.val

theorem original_cofactor_matrix_reads {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z}
    {s:MachineState} (raw:AbsoluteAdjugateSources D z pick s):
    rawMatrix s.memory (s.indices 113711) r n=originalCofactorMatrix false D z pick ∧
    (rawMatrix s.memory (s.indices 113712) n l)ᴴ=originalCofactorMatrix true D z pick:=by
  constructor
  · ext k i
    simpa [originalCofactorMatrix,orientedAdjugateWord,k.isLt] using raw.R k i
  · ext k i
    change star (rawMatrix s.memory (s.indices 113712) n l i k)=_
    rw [raw.L];simp [originalCofactorMatrix,orientedAdjugateWord,k.isLt]
end NLARootBatch.MomentConstruction
end
