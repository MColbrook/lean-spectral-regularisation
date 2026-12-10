module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairRootWork; original source SHA256
5d48a50fa8be71d2503257a3f72cd72907457bf9ddd788b1c50aa4a92173e6a4. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairExecutionWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairSelectionWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairTablePersistenceWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairDenominatorPersistenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairRoot
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree NLARectangularCropRoot
open NLASelectedCofactorBatchInvariant NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram NLAFFTClientResolventCofactorPairData
open NLAFFTClientResolventCofactorPairPersistence NLAFFTClientResolventCofactorPairSelection NLAFFTClientResolventCofactorPairTablePersistence
open NLAFFTClientResolventCofactorPairDenominatorPersistence NLAFFTClientResolventCofactorPairDenominator NLAFFTClientResolventCofactorPairWordFrames

structure Output (radix n r s lambda Q F S queries count B ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (pairProgram radix) ticks initial=some final
  halted : Halted (pairProgram radix) final
  returned : NLAFFTClientResolventCofactorPairReturn.Returned radix n r s count S B final
  adjoint : readRect final.memory B s n=(readRect initial.memory S n s)ᴴ
  originalS : readRect final.memory S n s=readRect initial.memory S n s
  rightMatrices : ∀node,node<count → nodeMatrix r (rightTable n r s S B) node final.memory=
    smallMatrix true n r s queries lambda F B Q node final.memory
  leftMatrices : ∀node,node<count → nodeMatrix s (leftTable radix n r s count S B) node final.memory=
    smallMatrix false n s r queries lambda Q F B node final.memory
  rightVectors : ∀node,node<count → SelectedVectors true n r s count queries lambda F B Q node
    (rightBase radix n r s count S B) final.memory final.memory
  leftVectors : ∀node,node<count → SelectedVectors false n s r count queries lambda Q F B node
    (leftBase radix n r s count S B) final.memory final.memory
  rightDenominators : ∀node,node<count → readComplex final.memory (rightP0 n r s count S B) node=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex final.memory lambda)).eval
      (readComplex final.memory queries node)
  leftDenominators : ∀node,node<count → readComplex final.memory (leftP0 radix n r s count S B) node=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex final.memory lambda)).eval
      (readComplex final.memory queries node)
  rightNonzero : ∀node,node<count → readComplex final.memory (rightP0 n r s count S B) node≠0
  leftNonzero : ∀node,node<count → readComplex final.memory (leftP0 radix n r s count S B) node≠0
  memory : ∀x,x<B ∨ finalEnd radix n r s count S B ≤ x → final.memory x=initial.memory x
  indices : ∀i,57600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventCofactorPairProgram.clock radix n r s count queries

theorem pairProgram_correct (radix n r s lambda Q F S queries count B : ℕ) (hRadix : 32 ≤ radix)
    (state : MachineState) (hp : state.pc=0) (h : Inputs n r s lambda Q F S queries count B state)
    (hl : lambda+2*n ≤ B) (hQ : Q+2*n*r ≤ B) (hF : F+2*r*s ≤ B) (hS : S+2*n*s ≤ B)
    (hq : queries+2*count ≤ B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex state.memory queries j≠readComplex state.memory lambda i) :
    ∃ticks final,Output radix n r s lambda Q F S queries count B ticks state final := by
  obtain ⟨ta,tr,tl,a,b,c,final,hA,hR,hL,hReturn,he,hh,hClock⟩:=
    NLAFFTClientResolventCofactorPairExecution.execute_stages radix n r s lambda Q F S queries count B hRadix
      state hp h hl hQ hF hq hAway
  have hMemory:=memory_final radix n r s lambda Q F S queries count B ta tr tl state a b c final hA hR hL hReturn
  have hAwayFinal:=away_of_prefix n count lambda queries B final.memory state.memory hl hq
    (fun x hx=>hMemory x (Or.inl hx)) hAway
  refine ⟨ta+(tr+(tl+16)),final,he,hh,hReturn.returned,
    adjoint_final radix n r s lambda Q F S queries count B ta tr tl state a b c final hA hR hL hReturn,
    readRect_congr_prefix n s S B final.memory state.memory hS (fun x hx=>hMemory x (Or.inl hx)),
    ?_,?_,?_,?_,?_,?_,?_,?_,hMemory,?_,?_,hClock⟩
  · intro node hn
    exact right_matrices radix n r s lambda Q F S queries count B tr tl node a b c final hR hL hReturn hn hl hq hQ hF
  · intro node hn
    exact left_matrices radix n r s lambda Q F S queries count B tl node b c final hL hReturn hn hl hq hQ hF
  · intro node hn
    exact right_vectors radix n r s lambda Q F S queries count B tr tl node a b c final hR hL hReturn hn hl hq hQ hF
  · intro node hn
    exact left_vectors radix n r s lambda Q F S queries count B tl node b c final hL hReturn hn hl hq hQ hF
  · intro node hn
    exact right_denominators radix n r s lambda Q F S queries count B tr tl node a b c final hR hL hReturn hn hl hq
  · intro node hn
    exact left_denominators radix n r s lambda Q F S queries count B tl node b c final hL hReturn hn hl hq
  · intro node hn
    rw [right_denominators radix n r s lambda Q F S queries count B tr tl node a b c final hR hL hReturn hn hl hq]
    exact value_ne_zero n count lambda queries node final.memory hn hAwayFinal
  · intro node hn
    rw [left_denominators radix n r s lambda Q F S queries count B tl node b c final hL hReturn hn hl hq]
    exact value_ne_zero n count lambda queries node final.memory hn hAwayFinal
  · intro i hi
    exact (hReturn.indices i hi).trans ((hL.indices i hi).trans ((hR.indices i hi).trans (hA.indices i hi)))
  · intro i hi
    exact (congrFun hReturn.reals i).trans ((hL.reals i hi).trans ((hR.reals i hi).trans (hA.reals i hi)))

end NLAFFTClientResolventCofactorPairRoot
