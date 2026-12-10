module

/- Attributed actual stored-vector consumer port of StoredCandidateRootWork; original strict
source SHA256 6fa15f77bee75614c378c05d5956eae4b3369db95ff885d4cce3b9c5d0e511ae. Actual
Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation.Implementation.FFTClientStoredCandidateRootDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientStoredCandidateGeometry NLAFFTClientStoredCandidateProgram NLAFFTClientStoredCandidateCalls NLAFFTClientStoredCandidateData
open NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMeaning NLAFFTClientStoredCandidateRootData
variable {q R : ℕ}

theorem candidateProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (n r s lambda z Q C L SH X W B : ℕ)
    (state : MachineState) (hp : state.pc=0) (hInput : Inputs n r s lambda z Q C L SH X W B state)
    (hlambda : lambda+2*n ≤ B) (hz : z+2*n ≤ B)
    (hQ : Q+2*n*r ≤ B) (hC : C+2*r*n ≤ B) (hL : L+2*n*s ≤ B)
    (hSH : SH+2*s*n ≤ B) (hX : X+2*n*n ≤ B) (hW : W+2*n*n ≤ B)
    (hA : Set.InjOn (readComplex state.memory z) (↑(Finset.range n)))
    (hBnodes : Set.InjOn (readComplex state.memory lambda) (↑(Finset.range n)))
    (hApart : ∀i j : Fin n,readComplex state.memory z i.val≠readComplex state.memory lambda j.val) :
    ∃ticks final,Output K scheme n r s lambda z Q C L SH X W B ticks state final := by
  obtain ⟨tp,preparedState,hpPrep⟩:=NLAFFTClientStoredCandidatePreparation.preparation_execute K scheme
    n r s lambda z Q C L SH X W B state hp hInput hC hQ hX
  have hpPrefix:=preparation_prefix K scheme n r s lambda z Q C L SH X W B tp state preparedState hpPrep
  have haPrep:=injective_prefix B z n state preparedState hpPrefix hz hA
  have hbPrep:=injective_prefix B lambda n state preparedState hpPrefix hlambda hBnodes
  have hapPrep:=apart_prefix B z lambda n state preparedState hpPrefix hz hlambda hApart
  obtain ⟨tt,final,htTail⟩:=NLAFFTClientStoredCandidateTail.tail_execute K scheme hK hq
    n r s lambda z Q C L SH X W B preparedState hpPrep.pc hpPrep.cached
    hlambda hz hL hSH hW haPrep hbPrep hapPrep
  have hRight:=right_value_from_preparation K scheme n r s lambda z Q C L SH X W B tp
    state preparedState hpPrep hlambda hz
  have hLeft:=left_value_from_preparation K scheme n r s lambda z Q C L SH X W B tp
    state preparedState hpPrep hlambda hz hL hSH hW
  refine ⟨tp+tt,final,?_,program_halted K scheme final htTail.pc,htTail.pc,?_,htTail.returned,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hpPrep.execution,Option.bind_some]
    exact htTail.execution
  · have hpClock:=hpPrep.clock
    have htClock:=htTail.clock
    unfold NLAFFTClientStoredCandidateProgram.clock
    omega
  · intro i j
    exact (htTail.rightWords i j).trans (congrArg (fun A=>A i j) hRight)
  · intro i j
    exact (htTail.leftWords i j).trans (congrArg (fun A=>A i j) hLeft)
  · intro x hx hout
    have hpOut : x<B ∨ xTranspose n r s B+2*n*n ≤ x := by
      obtain ⟨hBC,hCQ,hQX,hXP,hPR,hRL,hLE⟩:=ordered n r s B
      rcases hout with h|h
      · exact Or.inl h
      · right;omega
    exact (htTail.memory x hx hout).trans (hpPrep.memory x hpOut)
  · intro i hi
    exact (htTail.indices i hi).trans (hpPrep.indices i hi)
  · intro i hi
    exact (htTail.reals i hi).trans (hpPrep.reals i hi)

end NLAFFTClientStoredCandidateRoot
