module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairContractWork; original source SHA256
e16c0614504b28393bf8eefefa8c6da0dd43c59a809e05cd48c94ea805675877. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairContract
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryProductAlgebra NLAGeneralRectangularProductWords
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning NLAFFTClientResolventQueryCofactorFrames
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorTailFrames

structure Contract (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (initial final : MachineState) : Prop where
  returned : NLAFFTClientResolventQueryCofactorReturn.Returned onLeft radix n k count B final
  selected : ∀node,node<count → SelectedVectors onLeft n k p count queries lambda K L R node
    (vectorBase onLeft radix n k count B) initial.memory final.memory
  smallMatrices : ∀row,row<k → ∀col,col<k → ∀j,j<count →
    readComplex final.memory (productEnd n k B) (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)=
      (if row=col then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row col j initial.memory
  products : ∀row,row<NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀col,col<NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row col
  denominators : ∀j,j<count → readComplex final.memory (p0Base n k count (productEnd n k B)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (readComplex initial.memory queries j)
  memory : ∀x,x<B ∨ finalEnd onLeft radix n k count B ≤ x → final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i

theorem of_root (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (a b c d : MachineState)
    (h : NLAFFTClientResolventQueryCofactorRoot.Output onLeft radix n k p count queries lambda K L R B ticks b c)
    (hm : b.memory=a.memory) (hi : ∀i,56600 ≤ i → b.indices i=a.indices i)
    (hr : ∀i,41 ≤ i → b.registers i=a.registers i)
    (hmFinal : d.memory=c.memory) (hiFinal : d.indices=c.indices) (hrFinal : d.registers=c.registers) :
    Contract onLeft radix n k p count queries lambda K L R B a d := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨(congrFun hiFinal 0).trans h.returned.rows,
      (congrFun hiFinal 1).trans h.returned.columns,(congrFun hiFinal 15).trans h.returned.output,
      (congrFun hiFinal 16).trans h.returned.vectorEnd,(congrFun hiFinal 17).trans h.returned.fullEnd,
      (congrFun hiFinal 18).trans h.returned.peak,(congrFun hiFinal 19).trans h.returned.scratchStart⟩
  · intro node hn
    simpa only [hm,hmFinal] using h.selected node hn
  · simpa only [hm,hmFinal] using h.smallMatrices
  · simpa only [hm,hmFinal] using h.products
  · simpa only [hm,hmFinal] using h.denominators
  · intro x hx
    exact (congrFun hmFinal x).trans ((h.memory x hx).trans (congrFun hm x))
  · intro i hindex
    exact (congrFun hiFinal i).trans ((h.indices i hindex).trans (hi i hindex))
  · intro i hindex
    exact (congrFun hrFinal i).trans ((h.reals i hindex).trans (hr i hindex))

end NLAFFTClientResolventCofactorPairContract
