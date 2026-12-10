module

/- Attributed actual stored-vector consumer port of StoredCandidateRuntimeWork; original
strict source SHA256 1fb8293b307075f102c3eed4ffef2bf062d9c3f79481f4f018ab348dadce0702.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateProgramWork
public import SpectralRegularisation.Implementation.FFTClientCauchyWholeLogClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateRuntime
open NLAFFTClientStoredCandidateGeometry NLAFFTClientCauchyDenseTailData 

def transposePart (n r : ℕ) : ℕ :=
  NLAOrdinaryRectangularTransposeProgram.transposeClock r n+
  NLAOrdinaryRectangularTransposeProgram.transposeClock n r+
  2*NLAOrdinaryRectangularTransposeProgram.transposeClock n n+200

theorem clock_split (K q R n r s B : ℕ) :
    NLAFFTClientStoredCandidateProgram.clock K q R n r s B=
      wholeClock K q R n r n (scratchBase n r s B)+
      wholeClock K q R n s n (scratchBase n r s B)+transposePart n r := by
  unfold NLAFFTClientStoredCandidateProgram.clock transposePart
  omega


end NLAFFTClientStoredCandidateRuntime
