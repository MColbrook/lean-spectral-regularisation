module

public import SpectralRegularisation.Implementation.PositiveInverseSecondDescentWork
public import SpectralRegularisation.Implementation.FastGramInverseRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseSubtreeSpec
open Matrix DeterministicSpectralRegularisation
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAFastGramInverseRuntime
open NLAMatrixMemoryRefinement
open scoped ComplexOrder

/-- A successful subtree stops at the shared return guard, unexecuted. The
mutable array arena and exactly three relative stack words per level are the
only allowed memory changes. In particular the input matrix is preserved. -/
structure Outcome {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (level n base stack depth : ℕ) (initial final : MachineState) (ticks : ℕ) : Prop where
  execution : execute (inverseProgram scheme) ticks initial = some final
  returned : final.pc = address scheme 5
  clock : ticks ≤ inverseClock q R 2000 level
  dimension : final.indices 1100 = n
  base_eq : final.indices 1200 = base
  cursor : final.indices 1201 = stack
  depth_eq : final.indices 1202 = depth
  zero : final.indices 1110 = 0
  one : final.indices 1111 = 1
  two : final.indices 1112 = 2
  inverse : readMatrix final.memory (output base n) n*readMatrix initial.memory base n = 1
  memory : ∀ a, (a < output base n ∨ arenaEnd q R base n ≤ a) →
    (a < stack ∨ stack+3*level ≤ a) → final.memory a = initial.memory a
  indices : ∀ i, 1250 ≤ i → final.indices i = initial.indices i
  reals : ∀ i, 9 ≤ i → final.registers i = initial.registers i

theorem leaf_outcome {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (base stack depth : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1100 = 1) (hBase : s.indices 1200 = base)
    (hStack : s.indices 1201 = stack) (hDepth : s.indices 1202 = depth)
    (hPositive : (readMatrix s.memory base 1).PosDef) :
    ∃ final, Outcome scheme 0 1 base stack depth s final 23 := by
  have hz : NLAComplexScalarInverse.complexWord s.memory base ≠ 0 := by
    have h := NLAFastGramInverseAlgebra.scalar_pivot_nonzero (readMatrix s.memory base 1) hPositive
    simpa [readMatrix,NLAComplexScalarInverse.complexWord,NLAMatrixBlockGather.complexWord] using h
  obtain ⟨final,he,hp,hValue,hm,hFinalN,hFinalBase,hFinalStack,hFinalDepth,hZero,hOne,hTwo,hi,hr⟩ :=
    leaf_execution scheme base s hpc hN hBase hz
  have hMatrix : readMatrix final.memory (output base 1) 1 =
      NLAFastGramInverseAlgebra.scalarReciprocal (readMatrix s.memory base 1) := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [readMatrix,output,slot,NLAMatrixBlockGather.complexWord,NLAComplexScalarInverse.complexWord,
      NLAFastGramInverseAlgebra.scalarReciprocal] using hValue
  refine ⟨final,⟨he,hp,by rfl,hFinalN,hFinalBase,hFinalStack.trans hStack,hFinalDepth.trans hDepth,
    hZero,hOne,hTwo,?_,?_,hi,hr⟩⟩
  · change readMatrix final.memory (output base 1) 1*readMatrix s.memory base 1 = 1
    rw [hMatrix]
    exact (NLAFastGramInverseAlgebra.scalarReciprocal_correct _ hPositive).1
  · intro a ha hStackApart
    have hCoefficient := arenaCoefficient_ge q R
    have hOutside : a ≠ base+2 ∧ a ≠ base+3 := by
      rcases ha with ha|ha
      · simp only [output,slot,Nat.mul_one] at ha
        omega
      · unfold NLAPositiveInverseLayout.arenaEnd at ha
        simp only [Nat.mul_one] at ha
        omega
    exact hm a hOutside.1 hOutside.2

end NLAPositiveInverseSubtreeSpec
