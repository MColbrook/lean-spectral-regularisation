module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorCompletionWork; original source SHA256
c57beccf7ab4350b3067a31d114195cbc367c9223acc71e2be2a11caed24dcfe. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorFirstWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorSecondWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMeaningWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorCompletion
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryProductFrames NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorFrames

theorem selectedRows_after_calls (onLeft : Bool)
    (radix n k p count queries lambda K L R B tf tc node : ℕ) (s f c : MachineState)
    (hFirst : NLAFFTClientResolventQueryCofactorFirst.Output onLeft radix n k p count queries lambda K L R B tf s f)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c)
    (hn : node<count) :
    SelectedRows onLeft n k p queries lambda K L R node (smallEnd radix n k count B) s.memory c.memory := by
  have hCert:=hSecond.cofactor.values node hn
  have hm:=prepared_memory onLeft radix 2 3 cofactorAssignments f
  rw [hm] at hCert
  have hMatrix:=nodeMatrix_eq onLeft n k p count queries lambda K L R (productEnd n k B)
    node s.memory f.memory hn hFirst.values
  exact selectedRows_of_certified onLeft n k p queries lambda K L R (productEnd n k B) node
    (smallEnd radix n k count B) s.memory f.memory c.memory hMatrix hCert

theorem readComplex_after_second (onLeft : Bool)
    (radix n k p count queries lambda K L R B tc base width index : ℕ) (f c : MachineState)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c)
    (hEnd : base+2*width ≤ smallEnd radix n k count B) (hi : index<width) :
    readComplex c.memory base index=readComplex f.memory base index :=
  readComplex_before c.memory f.memory base width (smallEnd radix n k count B) index
    hEnd hi (fun x hx=>hSecond.memory x (Or.inl hx))

theorem memory_after_calls (onLeft : Bool)
    (radix n k p count queries lambda K L R B tf tc : ℕ) (s f c : MachineState)
    (hFirst : NLAFFTClientResolventQueryCofactorFirst.Output onLeft radix n k p count queries lambda K L R B tf s f)
    (hSecond : NLAFFTClientResolventQueryCofactorSecond.Output onLeft radix n k p count queries lambda K L R B tc f c) :
    ∀x,x<B ∨ cofactorEnd radix n k count B ≤ x → c.memory x=s.memory x := by
  have hb:=base_le_smallEnd radix n k count B
  have he:=smallEnd_le_cofactorEnd radix n k count B
  intro x hx
  rcases hx with hx|hx
  · exact (hSecond.memory x (Or.inl (by omega))).trans (hFirst.memory x (Or.inl hx))
  · exact (hSecond.memory x (Or.inr hx)).trans (hFirst.memory x (Or.inr (by omega)))

end NLAFFTClientResolventQueryCofactorCompletion
