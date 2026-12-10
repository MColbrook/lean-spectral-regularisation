module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTailFramesWork; original source SHA256
e42342c73912f2a74ced85cf66a6f2c4ee66f3594e43026f9436ecbfe1c4f451. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorCompletionWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransposeWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTailFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventQueryCofactorFrames NLAFFTClientResolventQueryCofactorCompletion

theorem small_words_preserved (onLeft : Bool)
    (radix n k p count queries lambda K L R B tc tt base width index : ℕ) (f c t z : MachineState)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c)
    (hThird : NLAFFTClientResolventQueryCofactorTransposeData.Output onLeft radix n k p count queries lambda K L R B tt c t)
    (hReturn : NLAFFTClientResolventQueryCofactorReturn.Output onLeft radix n k count B t z)
    (hEnd : base+2*width ≤ smallEnd radix n k count B) (hi : index<width) :
    readComplex z.memory base index=readComplex f.memory base index := by
  have hc:=readComplex_after_second onLeft radix n k p count queries lambda K L R B tc
    base width index f c hSecond hEnd hi
  have ht:=readComplex_before t.memory c.memory base width (cofactorEnd radix n k count B) index
    (hEnd.trans (smallEnd_le_cofactorEnd radix n k count B)) hi
    (fun x hx=>hThird.memory x (Or.inl hx))
  have hz : readComplex z.memory base index=readComplex t.memory base index := by rw [hReturn.memory]
  exact hz.trans (ht.trans hc)

theorem selected_vectors (onLeft : Bool)
    (radix n k p count queries lambda K L R B tf tc tt node : ℕ) (s f c t z : MachineState)
    (hFirst : NLAFFTClientResolventQueryCofactorFirst.Output onLeft radix n k p count queries lambda K L R B tf s f)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c)
    (hThird : NLAFFTClientResolventQueryCofactorTransposeData.Output onLeft radix n k p count queries lambda K L R B tt c t)
    (hReturn : NLAFFTClientResolventQueryCofactorReturn.Output onLeft radix n k count B t z)
    (hn : node<count) :
    SelectedVectors onLeft n k p count queries lambda K L R node (vectorBase onLeft radix n k count B)
      s.memory z.memory := by
  have hRows:=selectedRows_after_calls onLeft radix n k p count queries lambda K L R B tf tc node
    s f c hFirst hSecond hn
  have hVectors:=selectedVectors_of_rows onLeft n k p count queries lambda K L R node
    (smallEnd radix n k count B) (vectorBase onLeft radix n k count B) s.memory c.memory t.memory
    hRows (fun i=>hThird.values node hn i.val i.isLt)
  simpa only [hReturn.memory] using hVectors

theorem memory_final (onLeft : Bool)
    (radix n k p count queries lambda K L R B tf tc tt : ℕ) (s f c t z : MachineState)
    (hFirst : NLAFFTClientResolventQueryCofactorFirst.Output onLeft radix n k p count queries lambda K L R B tf s f)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c)
    (hThird : NLAFFTClientResolventQueryCofactorTransposeData.Output onLeft radix n k p count queries lambda K L R B tt c t)
    (hReturn : NLAFFTClientResolventQueryCofactorReturn.Output onLeft radix n k count B t z) :
    ∀x,x<B ∨ finalEnd onLeft radix n k count B ≤ x → z.memory x=s.memory x := by
  have hb:=base_le_smallEnd radix n k count B
  have hsc:=smallEnd_le_cofactorEnd radix n k count B
  have he:=cofactorEnd_le_final onLeft radix n k count B
  have hCalls:=memory_after_calls onLeft radix n k p count queries lambda K L R B tf tc s f c hFirst hSecond
  intro x hx
  rcases hx with hx|hx
  · exact (congrFun hReturn.memory x).trans
      ((hThird.memory x (Or.inl (by omega))).trans (hCalls x (Or.inl hx)))
  · exact (congrFun hReturn.memory x).trans
      ((hThird.memory x (Or.inr hx)).trans (hCalls x (Or.inr (by omega))))

end NLAFFTClientResolventQueryCofactorTailFrames
