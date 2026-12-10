module

/- Attributed source port of BatchedGeneralQRemainderPlacementWork; original pinned source SHA256 52326b4fb33c6e0505b659aa42b7981679c0c63b4f1a98974c3e8222b9c9f74a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderPlacement
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData

theorem quotient_base_after_input (L : Layout) :
    L.base ≤ NLAFFTClientBatchedGeneralQLiftExecution.resultBase (liftLayout L) := by
  have h : NLAFFTClientBatchedGeneralQLiftData.buffer (liftLayout L) ≤
      NLAFFTClientBatchedGeneralQLiftExecution.sourceBase (liftLayout L) :=
    NLAFFTClientBatchedCoreArbitraryOrderData.buffer_before_final
      (NLAFFTClientBatchedGeneralQLiftData.coreLayout (liftLayout L))
      (NLAFFTClientBatchedCoreArbitraryOrderSelection.precision (NLAFFTClientBatchedGeneralQLiftData.coreLayout (liftLayout L)))
  have hb:=(base_before_lift L).trans ((NLAFFTClientBatchedGeneralQLiftData.base_before_buffer (liftLayout L)).trans h)
  dsimp only [NLAFFTClientBatchedGeneralQLiftExecution.resultBase,NLAFFTClientBatchedGeneralQLiftCropEntries.reverseBase,
    NLAFFTClientBatchedGeneralQLiftCropEntries.cropBase]
  omega

theorem arena_formula (L : Layout) (qbase : ℕ) :
    arena L qbase=resultBase L qbase+10*(L.rhs*count L)+6*(L.width*L.n+L.n)+34*count L+
      L.usource+L.vsource+2*commonBase L qbase+paddedRight L qbase+paddedModulus L qbase+
        paddedQuotient L qbase+firstBase L qbase+secondBase L qbase := by
  dsimp only [arena,coarseEnd]
  ring

theorem quotient_count_sub (L : Layout) : quotientCount L=count L-1 := by
  dsimp only [quotientCount,NLABatchedGeneralQOrderLift.quotientCount,count]
  omega

theorem modulus_count_sub (L : Layout) : L.n+1-((L.n+1)-count L)=modulusCount L := by
  dsimp only [modulusCount]
  omega

end NLAFFTClientBatchedGeneralQRemainderPlacement
