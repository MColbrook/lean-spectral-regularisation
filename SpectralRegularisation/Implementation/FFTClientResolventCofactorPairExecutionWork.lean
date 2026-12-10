module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairExecutionWork; original source SHA256
fe900fe865b11587967ff61f2cbdb22395c4eaa64d3f77b9414fe41b7995fc82. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairAdjointWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairRightWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairLeftWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairReturnWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairWordFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData NLAFFTClientResolventCofactorPairWordFrames

theorem execute_stages (radix n r s lambda Q F S queries count B : ℕ) (hRadix : 32 ≤ radix)
    (state : MachineState) (hp : state.pc=0) (h : Inputs n r s lambda Q F S queries count B state)
    (hl : lambda+2*n ≤ B) (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) (hq : queries+2*count ≤ B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex state.memory queries j≠readComplex state.memory lambda i) :
    ∃ta tr tl a b c final,
      NLAFFTClientResolventCofactorPairAdjoint.Output radix n r s lambda Q F S queries count B ta state a ∧
      NLAFFTClientResolventCofactorPairRight.Output radix n r s lambda Q F S queries count B tr a b ∧
      NLAFFTClientResolventCofactorPairLeft.Output radix n r s lambda Q F S queries count B tl b c ∧
      NLAFFTClientResolventCofactorPairReturn.Output radix n r s count S B c final ∧
      execute (pairProgram radix) (ta+(tr+(tl+16))) state=some final ∧ Halted (pairProgram radix) final ∧
      ta+(tr+(tl+16)) ≤ clock radix n r s count queries := by
  obtain ⟨ta,a,ha⟩:=NLAFFTClientResolventCofactorPairAdjoint.adjoint_execute radix n r s lambda Q F S queries count B state hp h
  have hBA:=base_le_adjointEnd n s S B
  have hAR:=adjointEnd_le_rightEnd radix n r s count S B
  have hAwayA:=away_of_prefix n count lambda queries B a.memory state.memory hl hq
    (fun x hx=>ha.memory x (Or.inl hx)) hAway
  obtain ⟨tr,b,hb⟩:=NLAFFTClientResolventCofactorPairRight.right_execute radix n r s lambda Q F S queries count B
    hRadix a ha.pc ha.cache (hl.trans hBA) (hF.trans hBA) (hQ.trans hBA) (hq.trans hBA) hAwayA
  have hAwayB:=away_of_prefix n count lambda queries (adjointEnd n s S B) b.memory a.memory
    (hl.trans hBA) (hq.trans hBA) (fun x hx=>hb.memory x (Or.inl hx)) hAwayA
  obtain ⟨tl,c,hc⟩:=NLAFFTClientResolventCofactorPairLeft.left_execute radix n r s lambda Q F S queries count B
    hRadix b hb.pc hb.cache hb.contract.returned.output hb.contract.returned.vectorEnd hb.contract.returned.fullEnd
    (hl.trans (hBA.trans hAR)) (hF.trans (hBA.trans hAR)) (hQ.trans (hBA.trans hAR))
    (hq.trans (hBA.trans hAR)) hAwayB
  obtain ⟨final,hfinal⟩:=NLAFFTClientResolventCofactorPairReturn.return_execute radix n r s lambda Q F S queries count B
    c hc.pc hc.cache hc.rightBase hc.rightVectorEnd hc.rightEnd hc.contract.returned.output
    hc.contract.returned.vectorEnd hc.contract.returned.fullEnd
  refine ⟨ta,tr,tl,a,b,c,final,ha,hb,hc,hfinal,?_,program_halted radix final hfinal.pc,?_⟩
  · rw [execute_add,ha.execution,Option.bind_some,execute_add,hb.execution,Option.bind_some,
      execute_add,hc.execution,Option.bind_some]
    exact hfinal.execution
  · have hta:=ha.clock
    have htr:=hb.clock
    have htl:=hc.clock
    unfold clock
    omega

end NLAFFTClientResolventCofactorPairExecution
