module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTransposeDataWork; original source SHA256
24570052576c7465d9ca3932adde36d4c60d21148d03a06b40dbcdd0e7470b2a. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTransposeData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorData

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (cofactorProgram onLeft radix) ticks initial=some final
  pc : final.pc=address onLeft radix 6
  cache : Cache n k p count queries lambda K L R B final
  base : final.indices 56514=vectorBase onLeft radix n k count B
  vectorEnd : (if onLeft then final.indices 17 else final.indices 16)=
    NLAFFTClientResolventQueryCofactorGeometry.vectorEnd onLeft radix n k count B
  fullEnd : final.indices 17=NLAFFTClientResolventQueryCofactorGeometry.finalEnd onLeft radix n k count B
  values : ∀node,node<count → ∀i,i<k →
    readComplex final.memory (vectorBase onLeft radix n k count B) (selectedIndex onLeft count k node i)=
      readComplex initial.memory (smallEnd radix n k count B) (node*k+i)
  memory : ∀x,x<cofactorEnd radix n k count B ∨
    NLAFFTClientResolventQueryCofactorGeometry.finalEnd onLeft radix n k count B ≤ x → final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ (if onLeft then NLAOrdinaryRectangularTransposeProgram.transposeClock count k else 0)+8

end NLAFFTClientResolventQueryCofactorTransposeData
