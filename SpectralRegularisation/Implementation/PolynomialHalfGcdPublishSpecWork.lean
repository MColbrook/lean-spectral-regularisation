module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeSpecWork

@[expose] public section

/-! Actual final payload of the single HGCD controller, refined to the
canonical recursive postcondition. Its inputs are semantic/data invariants
at the payload address, not a child trace or an output polynomial oracle. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdPublishSpec
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdNodeSpec NLAPolynomialHalfGcdAlgebra
open NLAPolynomialHalfGcdProgram
open NLAResultantScalarFactorMachine (word)
open NLAPolynomialTransformScalarWriter (TransformWords)

attribute [local irreducible] rootProgram address blockLengths

theorem publish_completed (radix : ℕ) (f g : Polynomial ℂ) (parentInitial current : MachineState)
    (hpc : current.pc = address radix 21)
    (hArena : current.indices 1600 = parentInitial.indices 1600)
    (hCursor : current.indices 1590 = parentInitial.indices 1590)
    (hStack : current.indices 1605 = parentInitial.indices 1605)
    (hFrontier : parentInitial.indices 1601 ≤ current.indices 1601)
    (hPositive : 0 < current.indices 1609) (hCount : current.indices 1609 ≤ f.natDegree+1)
    (hEnd : current.indices 1608+8*current.indices 1609 ≤ current.indices 1601)
    (hWords : TransformWords current.memory (parentInitial.indices 1600+current.indices 1608) (current.indices 1609)
      (partialTransform ((f.natDegree+1)/2) f g))
    (hSupport : ∀ r < 4, (NLAPolynomialMatrixJoin.entry (partialTransform ((f.natDegree+1)/2) f g) r).degree <
      (current.indices 1609 : WithBot ℕ))
    (hDegree : current.indices 1511 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.natDegree)
    (hLeading : word current 36 37 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.leadingCoeff)
    (hWeight : word current 32 33 = NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g)
    (hParity : current.indices 1516 ≤ 1)
    (hDeterminant : determinant (partialTransform ((f.natDegree+1)/2) f g) = C ((-1:ℂ)^(current.indices 1516))) :
    ∃ final, execute (rootProgram radix) 11 current = some final ∧
      Completed radix f g parentInitial final ∧ final.memory = current.memory ∧
      (∀ i, i ≠ 1550 → i ≠ 1620 → i ≠ 1621 → final.indices i = current.indices i) ∧
      (∀ i, i < 48 ∨ 54 ≤ i → final.registers i = current.registers i) := by
  obtain ⟨v,ev,sv,pcV,degreeV,parityV,weightV,leadingV,detV,memV,metaV,regV⟩ :=
    NLAPolynomialHalfGcdPayload.publishProgram_correct {current with pc := 0} rfl hParity
  let final := callResult radix 21 5 v
  have trace := execute_call radix 21 5 NLAPolynomialHalfGcdPayload.publishProgram (by decide) rfl
    current v hpc 10 ev sv
  have index (i : ℕ) (h50 : i ≠ 1550) (h20 : i ≠ 1620) (h21 : i ≠ 1621) :
      final.indices i = current.indices i := metaV i h50 h20 h21
  refine ⟨final,trace,?_,memV,metaV,regV⟩
  refine {
    pc := rfl
    arena := (index 1600 (by decide) (by decide) (by decide)).trans hArena
    cursor := (index 1590 (by decide) (by decide) (by decide)).trans hCursor
    stack := (index 1605 (by decide) (by decide) (by decide)).trans hStack
    frontier_mono := ?_
    count_positive := ?_
    count_le_rank := ?_
    matrix_before_frontier := ?_
    matrix_words := ?_
    matrix_support := ?_
    first_degree := degreeV.trans hDegree
    first_leading := leadingV.trans hLeading
    weight := weightV.trans hWeight
    parity_bound := parityV.trans_le hParity
    determinant := ?_
    determinant_sign := ?_ }
  · rw [index 1601 (by decide) (by decide) (by decide)];exact hFrontier
  · rw [index 1609 (by decide) (by decide) (by decide)];exact hPositive
  · rw [index 1609 (by decide) (by decide) (by decide)];exact hCount
  · rw [index 1608 (by decide) (by decide) (by decide),index 1609 (by decide) (by decide) (by decide),
      index 1601 (by decide) (by decide) (by decide)];exact hEnd
  · change TransformWords v.memory _ _ _
    rw [memV,index 1608 (by decide) (by decide) (by decide),index 1609 (by decide) (by decide) (by decide)]
    exact hWords
  · simpa only [index 1609 (by decide) (by decide) (by decide)] using hSupport
  · exact hDeterminant.trans (congrArg C detV.symm)
  · exact detV.trans (congrArg (fun k => (-1:ℂ)^k) parityV.symm)

end NLAPolynomialHalfGcdPublishSpec
end
