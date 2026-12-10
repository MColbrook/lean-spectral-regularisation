module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairRuntimeWork; original source SHA256
da33c768105421b947b1e0f2a64a8b5724a757f7c15d5d39ec7711badcb5eee3. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairProgramWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairRuntime
open NLAFFTClientResolventCofactorPairProgram

theorem clock_bound (radix n r s count queries : ℕ) :
    clock radix n r s count queries ≤ 80*(n+s+1)^2+
      (NLAFFTClientResolventQuerySmallProgram.clock true radix n r s count queries+
        2200*(count+1)*(r+1)^5+21*(count*r+r+1)+50)+
      (NLAFFTClientResolventQuerySmallProgram.clock false radix n s r count queries+
        2200*(count+1)*(s+1)^5+21*(count*s+s+1)+50)+80 := by
  have hR:=NLAFFTClientResolventQueryCofactorRuntime.clock_bound true radix n r s count queries
  have hL:=NLAFFTClientResolventQueryCofactorRuntime.clock_bound false radix n s r count queries
  unfold clock
  omega

end NLAFFTClientResolventCofactorPairRuntime
