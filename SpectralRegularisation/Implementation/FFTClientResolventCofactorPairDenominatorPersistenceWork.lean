module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairDenominatorPersistenceWork; original source SHA256
26bf4610841c161495e5585a0cb217ea257267df8dfef6169a629ed1e1b098c2. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairPersistenceWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairDenominatorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairDenominatorPersistence
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientResolventQueryProductFrames NLAFFTClientResolventQueryCofactorFrames NLAFFTClientResolventQueryCofactorGeometry
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram NLAFFTClientResolventCofactorPairCalls
open NLAFFTClientResolventCofactorPairPersistence NLAFFTClientResolventCofactorPairDenominator

def rightP0 (n r s count S B : ℕ) : ℕ := p0Base n r count (productEnd n r (adjointEnd n s S B))

def leftP0 (radix n r s count S B : ℕ) : ℕ := p0Base n s count (productEnd n s (rightEnd radix n r s count S B))

theorem right_denominators (radix n r s lambda Q F S queries count B tr tl node : ℕ) (a b c final : MachineState)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B) :
    readComplex final.memory (rightP0 n r s count S B) node=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex final.memory lambda)).eval
        (readComplex final.memory queries node) := by
  have he : rightP0 n r s count S B+2*count ≤ rightEnd radix n r s count S B :=
    (p0_end_before_smallEnd radix n r count (adjointEnd n s S B)).trans
      (smallEnd_le_final true radix n r count (adjointEnd n s S B))
  have hRead:=readComplex_before final.memory b.memory (rightP0 n r s count S B) count
    (rightEnd radix n r s count S B) node he hn
    (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)
  have hValue:=hR.contract.denominators node hn
  have hmA:=prepared_memory radix 2 3 rightAssignments a
  rw [hmA] at hValue
  have hB:=base_le_adjointEnd n s S B
  have hEval:=value_congr_prefix n count lambda queries node (adjointEnd n s S B) final.memory a.memory
    hn (hl.trans hB) (hq.trans hB)
    (after_calls_prefix radix n r s lambda Q F S queries count B tr tl a b c final hR hL hReturn)
  exact hRead.trans (hValue.trans hEval.symm)

theorem left_denominators (radix n r s lambda Q F S queries count B tl node : ℕ) (b c final : MachineState)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B) :
    readComplex final.memory (leftP0 radix n r s count S B) node=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex final.memory lambda)).eval
        (readComplex final.memory queries node) := by
  have hRead : readComplex final.memory (leftP0 radix n r s count S B) node=
      readComplex c.memory (leftP0 radix n r s count S B) node := by rw [hReturn.memory]
  have hValue:=hL.contract.denominators node hn
  have hmB:=prepared_memory radix 4 5 leftAssignments b
  rw [hmB] at hValue
  have hB:=(base_le_adjointEnd n s S B).trans (adjointEnd_le_rightEnd radix n r s count S B)
  have hEval:=value_congr_prefix n count lambda queries node (rightEnd radix n r s count S B) final.memory b.memory
    hn (hl.trans hB) (hq.trans hB)
    (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)
  exact hRead.trans (hValue.trans hEval.symm)

end NLAFFTClientResolventCofactorPairDenominatorPersistence
