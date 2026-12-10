module

public import SpectralRegularisation.Implementation.SourceGramKernelCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramGenerators
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLASourceGramCallTools NLARectangularCropRoot NLAStructuredInverseRawInput NLASourceStructuredGramAlgebra
open scoped ComplexConjugate

def generatorSources : List Program := [
  program leftStackArguments,NLASourceRowStackProgram.stackProgram,
  program leftGeneratorArguments,NLARectangularConjugateTranspose.transposeProgram,
  program rightGeneratorArguments,NLASourceRowStackProgram.stackProgram,
  program negativeAdjointArguments,NLARectangularConjugateTranspose.transposeProgram]

def generatorClock (n w : ℕ) : ℕ :=
  (24*w*n+28)+80*(w+w+n+1)^2+(24*w*n+28)+80*(w+n+1)^2+26

/-- Actual ordinary-array construction of both Gram generators and the
adjoint displacement's negative factor. Each copy/transpose is executed. -/
theorem generator_trace (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution generatorSources s ticks final ∧ ticks ≤ generatorClock n w ∧
      readRect final.memory (generatorLeft n w y u v anchor) n (w+w)=
        (stackRows (readRect s.memory (negativeV n w y u v anchor) w n)
          (readRect s.memory (thinProduct n w y u v anchor) w n))ᴴ ∧
      readRect final.memory (generatorRight n w y u v anchor) (w+w) n=
        stackRows (readRect s.memory (thinProduct n w y u v anchor) w n) (readRect s.memory v w n) ∧
      readRect final.memory (negativeAdjointV n w y u v anchor) n w=
        (readRect s.memory (negativeV n w y u v anchor) w n)ᴴ ∧
      Caches n w y u v anchor final ∧
      (∀ x<stacked n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have hNegEnd : negativeV n w y u v anchor+2*w*n ≤ stacked n w y u v anchor := by
    dsimp [stacked]
    nlinarith
  have hThinEnd : thinProduct n w y u v anchor+2*w*n ≤ stacked n w y u v anchor := by
    dsimp [stacked,negativeV]
    nlinarith
  have hVEnd : v+2*w*n ≤ stacked n w y u v anchor := by
    have hv := (raw_ends n w y u v anchor).2.2.1
    dsimp [stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    nlinarith
  have hLeftEnd : generatorLeft n w y u v anchor+2*n*(w+w) ≤ generatorRight n w y u v anchor := by
    dsimp [generatorRight]
    nlinarith
  have hRightEnd : generatorRight n w y u v anchor+2*(w+w)*n ≤ negativeAdjointV n w y u v anchor := by
    dsimp [negativeAdjointV]
    nlinarith
  have hStackEnd : stacked n w y u v anchor+2*(w+w)*n ≤ generatorLeft n w y u v anchor := by
    dsimp [generatorLeft]
    nlinarith
  obtain ⟨tStack,stack,heStack,htStack,hStack,hStackCache,hmStack,hiStack,hrStack⟩ :=
    stack_call leftStackArguments (by simp [argumentLists]) n w y u v anchor w n
      (negativeV n w y u v anchor) (thinProduct n w y u v anchor) (stacked n w y u v anchor) s h
      (left_stack_inputs _ _ _ _ _ _ {s with pc:=0} (reset_cache _ _ _ _ _ _ s h)) hNegEnd hThinEnd
  obtain ⟨tLeft,left,heLeft,htLeft,hLeft,hLeftCache,hmLeft,hiLeft,hrLeft⟩ :=
    transpose_call leftGeneratorArguments (by simp [argumentLists]) n w y u v anchor (w+w) n
      (stacked n w y u v anchor) (generatorLeft n w y u v anchor) stack hStackCache
      (left_generator_inputs _ _ _ _ _ _ {stack with pc:=0} (reset_cache _ _ _ _ _ _ stack hStackCache))
  obtain ⟨tRight,right,heRight,htRight,hRight,hRightCache,hmRight,hiRight,hrRight⟩ :=
    stack_call rightGeneratorArguments (by simp [argumentLists]) n w y u v anchor w n
      (thinProduct n w y u v anchor) v (generatorRight n w y u v anchor) left hLeftCache
      (right_generator_inputs _ _ _ _ _ _ {left with pc:=0} (reset_cache _ _ _ _ _ _ left hLeftCache))
      (by omega) (by omega)
  obtain ⟨tNeg,final,heNeg,htNeg,hNeg,hFinalCache,hmNeg,hiNeg,hrNeg⟩ :=
    transpose_call negativeAdjointArguments (by simp [argumentLists]) n w y u v anchor w n
      (negativeV n w y u v anchor) (negativeAdjointV n w y u v anchor) right hRightCache
      (negative_adjoint_inputs _ _ _ _ _ _ {right with pc:=0} (reset_cache _ _ _ _ _ _ right hRightCache))
  have hLeftRaw (x : ℕ) (hx : x<stacked n w y u v anchor) : left.memory x=s.memory x :=
    (hmLeft x (by omega)).trans (hmStack x hx)
  have hRightRaw (x : ℕ) (hx : x<stacked n w y u v anchor) : right.memory x=s.memory x :=
    (hmRight x (by omega)).trans (hLeftRaw x hx)
  have hFinalRaw (x : ℕ) (hx : x<stacked n w y u v anchor) : final.memory x=s.memory x :=
    (hmNeg x (by omega)).trans (hRightRaw x hx)
  have hFinalLeft (x : ℕ) (hx : x<generatorRight n w y u v anchor) : final.memory x=left.memory x :=
    (hmNeg x (by omega)).trans (hmRight x hx)
  have hTLeft : readRect left.memory (thinProduct n w y u v anchor) w n=
      readRect s.memory (thinProduct n w y u v anchor) w n :=
    readRect_prefix s.memory left.memory _ _ _ _ hThinEnd hLeftRaw
  have hVLeft : readRect left.memory v w n=readRect s.memory v w n :=
    readRect_prefix s.memory left.memory _ _ _ _ hVEnd hLeftRaw
  have hNegRight : readRect right.memory (negativeV n w y u v anchor) w n=
      readRect s.memory (negativeV n w y u v anchor) w n :=
    readRect_prefix s.memory right.memory _ _ _ _ hNegEnd hRightRaw
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append heStack heLeft) heRight) heNeg
  refine ⟨tStack+tLeft+tRight+tNeg,final,hAll,?_,?_,?_,?_,hFinalCache,hFinalRaw,?_,?_⟩
  · dsimp [generatorClock] at *
    simp only [leftStackArguments,leftGeneratorArguments,rightGeneratorArguments,negativeAdjointArguments,List.length_cons,List.length_nil] at htStack htLeft htRight htNeg
    omega
  · rw [readRect_prefix left.memory final.memory (generatorLeft n w y u v anchor) n (w+w) _ hLeftEnd hFinalLeft,hLeft,hStack]
  · rw [readRect_prefix right.memory final.memory (generatorRight n w y u v anchor) (w+w) n _ hRightEnd hmNeg,hRight,hTLeft,hVLeft]
  · rw [hNeg,hNegRight]
  · intro i hi
    exact (hiNeg i hi).trans ((hiRight i hi).trans ((hiLeft i hi).trans (hiStack i hi)))
  · intro i hi
    exact (hrNeg i hi).trans ((hrRight i hi).trans ((hrLeft i hi).trans (hrStack i hi)))

end NLASourceGramGenerators
