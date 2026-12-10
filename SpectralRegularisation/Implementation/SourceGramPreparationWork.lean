module

public import SpectralRegularisation.Implementation.SourceGramPrefixWork
public import SpectralRegularisation.Implementation.SourceGramGeneratorsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramPreparation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLASourceGramPrefix NLASourceGramGenerators NLARectangularCropRoot
  NLAStructuredInverseRawInput NLASourceAuxiliaryNodeValues NLASourceStructuredGramAlgebra
open scoped ComplexConjugate

def preparationSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  prefixSources scheme++generatorSources

theorem preparation_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Inputs n w y u v anchor s) :
    ∃ ticks final, ChainExecution (preparationSources scheme) s ticks final ∧
      ticks ≤ prefixClock q R n w+generatorClock n w ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (generatorLeft n w y u v anchor) n (w+w)=
        leftGenerator ((readRect s.memory u n w)ᴴ*readRect s.memory y n n) (readRect s.memory v w n) ∧
      readRect final.memory (generatorRight n w y u v anchor) (w+w) n=
        rightGenerator ((readRect s.memory u n w)ᴴ*readRect s.memory y n n) (readRect s.memory v w n) ∧
      readRect final.memory (negativeAdjointV n w y u v anchor) n w= -(readRect s.memory v w n)ᴴ ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tPrefix,prepared,hePrefix,htPrefix,hLeft,hRight,hY,hU,hT,hNeg,hPrefixCache,hmPrefix,hiPrefix,hrPrefix⟩ :=
    prefix_trace scheme hq n w y u v anchor s h
  obtain ⟨tGen,final,heGen,htGen,hUG,hVG,hNegAdj,hFinalCache,hmGen,hiGen,hrGen⟩ :=
    generator_trace n w y u v anchor prepared hPrefixCache
  have hBounds : leftNodes n w y u v anchor+2*n ≤ stacked n w y u v anchor ∧
      rightNodes n w y u v anchor+2*n ≤ stacked n w y u v anchor ∧
      adjointY n w y u v anchor+2*n*n ≤ stacked n w y u v anchor ∧
      adjointU n w y u v anchor+2*w*n ≤ stacked n w y u v anchor ∧
      base n w y u v anchor ≤ stacked n w y u v anchor := by
    dsimp [stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    constructor
    · omega
    constructor
    · omega
    constructor
    · omega
    constructor <;> nlinarith
  have hVPrefix : readRect prepared.memory v w n=readRect s.memory v w n := by
    apply readRect_prefix s.memory prepared.memory v w n _ _ hmPrefix
    convert (raw_ends n w y u v anchor).2.2.1 using 1 <;> ring
  refine ⟨tPrefix+tGen,final,NLAMatrixLinearForms.chainExecution_append hePrefix heGen,
    Nat.add_le_add htPrefix htGen,?_,?_,?_,?_,?_,?_,?_,hFinalCache,?_,?_,?_⟩
  · rw [nodeList_prefix prepared.memory final.memory _ _ _ hBounds.1 hmGen,hLeft]
  · rw [nodeList_prefix prepared.memory final.memory _ _ _ hBounds.2.1 hmGen,hRight]
  · rw [readRect_prefix prepared.memory final.memory _ _ _ _ hBounds.2.2.1 hmGen,hY]
  · rw [readRect_prefix prepared.memory final.memory _ _ _ _ hBounds.2.2.2.1 hmGen,hU]
  · rw [hUG,hNeg,hT]
    rfl
  · rw [hVG,hT,hVPrefix]
    rfl
  · rw [hNegAdj,hNeg,Matrix.conjTranspose_neg]
  · intro x hx
    exact (hmGen x (by omega)).trans (hmPrefix x hx)
  · intro i hi
    exact (hiGen i hi).trans (hiPrefix i hi)
  · intro i hi
    exact (hrGen i hi).trans (hrPrefix i hi)

end NLASourceGramPreparation
