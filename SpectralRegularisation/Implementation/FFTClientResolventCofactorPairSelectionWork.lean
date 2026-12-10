module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairSelectionWork; original source SHA256
01aa3c45906efc7cac760775d0ac680c4611b37d2853995ed64f8f06b787cf8f. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairPersistenceWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairSourceCongruenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairSelection
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram NLAFFTClientResolventCofactorPairCalls
open NLAFFTClientResolventCofactorPairWordFrames NLAFFTClientResolventCofactorPairValueFrames NLAFFTClientResolventCofactorPairPersistence
open NLAFFTClientResolventCofactorPairSourceCongruence NLAFFTClientResolventQueryCofactorMeaning NLAFFTClientResolventQueryCofactorFrames

theorem right_vectors (radix n r s lambda Q F S queries count B tr tl node : ℕ) (a b c final : MachineState)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) :
    SelectedVectors true n r s count queries lambda F B Q node (rightBase radix n r s count S B)
      final.memory final.memory := by
  have hs:=hR.contract.selected node hn
  have hmA:=prepared_memory radix 2 3 rightAssignments a
  rw [hmA] at hs
  have hMatrix:=right_small_congr n r s count queries lambda Q F S B node final.memory a.memory
    hn hl hq hQ hF (after_calls_prefix radix n r s lambda Q F S queries count B tr tl a b c final hR hL hReturn)
  apply selected_source_output_congr true n r s count queries lambda F B Q node
    (rightBase radix n r s count S B) a.memory final.memory b.memory final.memory hMatrix.symm hs
  intro i
  have hi : selectedIndex true count r node i.val<r*count := by
    simpa only [selectedIndex,↓reduceIte] using flat_index_lt r count i.val node i.isLt hn
  exact readComplex_before final.memory b.memory (rightBase radix n r s count S B) (r*count)
    (rightEnd radix n r s count S B) (selectedIndex true count r node i.val)
    (by simpa only [Nat.mul_assoc] using le_of_eq (right_payload_end radix n r s count S B)) hi
    (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)

theorem left_vectors (radix n r s lambda Q F S queries count B tl node : ℕ) (b c final : MachineState)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) :
    SelectedVectors false n s r count queries lambda Q F B node (leftBase radix n r s count S B)
      final.memory final.memory := by
  have hs:=hL.contract.selected node hn
  have hmB:=prepared_memory radix 4 5 leftAssignments b
  rw [hmB] at hs
  have hMatrix:=left_small_congr radix n r s count queries lambda Q F S B node final.memory b.memory
    hn hl hq hQ hF (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)
  apply selected_source_output_congr false n s r count queries lambda Q F B node
    (leftBase radix n r s count S B) b.memory final.memory c.memory final.memory hMatrix.symm hs
  intro i
  rw [hReturn.memory]

end NLAFFTClientResolventCofactorPairSelection
