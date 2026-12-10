module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorRuntimeWork; original source SHA256
6cf8afde336e808d2af4b143eff9fc298b08ab56070c0b63959650b95daa02e9. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorProgramWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorRuntime
open NLAFFTClientResolventQueryCofactorProgram

theorem clock_bound (onLeft : Bool) (radix n k p count queries : ℕ) :
    clock onLeft radix n k p count queries ≤
      NLAFFTClientResolventQuerySmallProgram.clock onLeft radix n k p count queries+
        2200*(count+1)*(k+1)^5+21*(count*k+k+1)+50 := by
  have hc:=NLASelectedCofactorBatchRuntime.clock_bound count k
  have ht : (if onLeft then NLAOrdinaryRectangularTransposeProgram.transposeClock count k else 0) ≤
      21*(count*k+k+1) := by
    cases onLeft
    · simp
    · exact NLAOrdinaryRectangularTransposeExecution.transposeClock_le_linear count k
  unfold clock
  omega

end NLAFFTClientResolventQueryCofactorRuntime
