module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairTablePersistenceWork; original source SHA256
6398e46188556a1dcbb03a0cb39aa411fafb91f0387a19cd4337e7c4a43387d1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairPersistenceWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairSourceCongruenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairTablePersistence
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchWords NLASelectedCofactorBatchInvariant
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram NLAFFTClientResolventCofactorPairCalls
open NLAFFTClientResolventCofactorPairPersistence NLAFFTClientResolventCofactorPairSourceCongruence

def rightTable (n r s S B : ℕ) : ℕ := productEnd n r (adjointEnd n s S B)

def leftTable (radix n r s count S B : ℕ) : ℕ := productEnd n s (rightEnd radix n r s count S B)

theorem right_matrices (radix n r s lambda Q F S queries count B tr tl node : ℕ) (a b c final : MachineState)
    (hR : NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) :
    nodeMatrix r (rightTable n r s S B) node final.memory=
      smallMatrix true n r s queries lambda F B Q node final.memory := by
  have hTable:=hR.contract.smallMatrices
  have hmA:=prepared_memory radix 2 3 rightAssignments a
  rw [hmA] at hTable
  have hOld:=nodeMatrix_eq true n r s count queries lambda F B Q (rightTable n r s S B) node a.memory b.memory hn hTable
  have hSource:=right_small_congr n r s count queries lambda Q F S B node final.memory a.memory hn hl hq hQ hF
    (after_calls_prefix radix n r s lambda Q F S queries count B tr tl a b c final hR hL hReturn)
  have hSep:=table_before_cofactor radix n r count (adjointEnd n s S B)
  have hBlock:=matrix_before_output count r (rightTable n r s S B)
    (smallEnd radix n r count (adjointEnd n s S B)) node hSep hn
  have hEnd : matrixBase r (rightTable n r s S B) node+2*r*r ≤ rightEnd radix n r s count S B :=
    hBlock.trans (smallEnd_le_final true radix n r count (adjointEnd n s S B))
  have hFrame:=matrixWords_prefix r (matrixBase r (rightTable n r s S B) node)
    (rightEnd radix n r s count S B) b.memory final.memory hEnd
    (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)
  exact hFrame.trans (hOld.trans hSource.symm)

theorem left_matrices (radix n r s lambda Q F S queries count B tl node : ℕ) (b c final : MachineState)
    (hL : NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c)
    (hReturn : NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final)
    (hn : node<count) (hl : lambda+2*n ≤ B) (hq : queries+2*count ≤ B)
    (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) :
    nodeMatrix s (leftTable radix n r s count S B) node final.memory=
      smallMatrix false n s r queries lambda Q F B node final.memory := by
  have hTable:=hL.contract.smallMatrices
  have hmB:=prepared_memory radix 4 5 leftAssignments b
  rw [hmB] at hTable
  have hOld:=nodeMatrix_eq false n s r count queries lambda Q F B (leftTable radix n r s count S B)
    node b.memory c.memory hn hTable
  have hSource:=left_small_congr radix n r s count queries lambda Q F S B node final.memory b.memory hn hl hq hQ hF
    (after_left_prefix radix n r s lambda Q F S queries count B tl b c final hL hReturn)
  have hFrame : nodeMatrix s (leftTable radix n r s count S B) node final.memory=
      nodeMatrix s (leftTable radix n r s count S B) node c.memory := by rw [hReturn.memory]
  exact hFrame.trans (hOld.trans hSource.symm)

end NLAFFTClientResolventCofactorPairTablePersistence
