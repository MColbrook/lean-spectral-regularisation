module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTransposeWork; original source SHA256
e323a6ffa53f71b1e4f6293efc786a31b4b7d99e166fe1aedad1e8f7b7ce4ad5. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransposeFalseWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransposeTrueWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTranspose
open DeterministicSpectralRegularisation
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorData
open NLAFFTClientResolventQueryCofactorTransposeData

theorem transpose_execute (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hp : s.pc=address onLeft radix 4)
    (h : Cache n k p count queries lambda K L R B s)
    (hRows : s.indices 56511=smallEnd radix n k count B)
    (hEnd : s.indices 17=cofactorEnd radix n k count B)
    (hRowEnd : s.indices 16=NLASelectedCofactorBatchLayout.workBase count k (smallEnd radix n k count B)) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  cases onLeft
  · exact NLAFFTClientResolventQueryCofactorTransposeFalse.transpose_false_execute radix n k p count
      queries lambda K L R B s hp h hRows hEnd hRowEnd
  · exact NLAFFTClientResolventQueryCofactorTransposeTrue.transpose_true_execute radix n k p count
      queries lambda K L R B s hp h hRows hEnd

end NLAFFTClientResolventQueryCofactorTranspose
