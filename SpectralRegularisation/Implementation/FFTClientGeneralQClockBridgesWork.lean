module

/- Exact algebraic equality between the logarithmic runtime model clocks
   and the integer clocks of the actual compiled general-Q clients. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientGeneralQClockBridges

theorem lift_clock_eq (K q R : ℕ) (L : NLAFFTClientBatchedGeneralQLiftData.Layout) :
    NLAFFTClientBatchedGeneralQLiftRuntime.modelClock K q R L =
      NLAFFTClientBatchedGeneralQLiftExecution.liftClock K q R L := by
  dsimp only [NLAFFTClientBatchedGeneralQLiftRuntime.modelClock,
    NLAFFTClientBatchedGeneralQLiftRuntime.extraClock,
    NLAFFTClientBatchedGeneralQLiftExecution.liftClock]
  omega

theorem quotient_clock_eq (K q R : ℕ) (L : NLAFFTClientBatchedGeneralQQuotientData.Layout) :
    NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock K q R L =
      NLAFFTClientBatchedGeneralQQuotientExecution.quotientClock K q R L := by
  dsimp only [NLAFFTClientBatchedGeneralQQuotientRuntime.modelClock,
    NLAFFTClientBatchedGeneralQQuotientExecution.quotientClock]
  rw [lift_clock_eq]

theorem remainder_clock_eq (K q R : ℕ) (L : NLAFFTClientBatchedGeneralQQuotientData.Layout) :
    NLAFFTClientBatchedGeneralQRemainderRuntime.modelClock K q R L =
      NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R L := by
  dsimp only [NLAFFTClientBatchedGeneralQRemainderRuntime.modelClock,
    NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock]
  rw [quotient_clock_eq]

end NLAFFTClientGeneralQClockBridges
