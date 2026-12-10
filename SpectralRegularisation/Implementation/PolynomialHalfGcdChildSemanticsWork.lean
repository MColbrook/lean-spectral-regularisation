module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeSpecWork

@[expose] public section

/-! Semantic consequences of a completed recursive child. These implications
do not claim to execute a child: the actual strong-recursion proof must first
derive Completed from that child's real trace. They identify exactly the
matrix and scalar data consumed by the already executed return/lift segment. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdChildSemantics
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift
open NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdExactLift
open NLAPolynomialHalfGcdBounds
open NLAPolynomialResultantPrefix NLAPolynomialResultantLift
open NLAPolynomialHalfGcdNodeSpec DeterministicSpectralRegularisation
open NLAResultantScalarFactorMachine (word)

theorem highPart_leading (shift : ℕ) (f : Polynomial ℂ) (hShift : shift ≤ f.natDegree) :
    (highPart shift f).leadingCoeff = f.leadingCoeff := by
  calc
    (highPart shift f).leadingCoeff = (highPart shift f).coeff (highPart shift f).natDegree := coeff_natDegree.symm
    _ = f.coeff f.natDegree := by
      rw [highPart_natDegree,NLAPolynomialHighPartMachine.highPart_coeff,Nat.sub_add_cancel hShift]
    _ = f.leadingCoeff := coeff_natDegree

theorem completed_high_child_fields (radix shift : ℕ) (f g : Polynomial ℂ)
    (hf : f ≠ 0) (hShift : shift ≤ f.natDegree) (hOrder : g.natDegree ≤ f.natDegree)
    (childInitial childFinal : MachineState)
    (child : Completed radix (highPart shift f) (highPart shift g) childInitial childFinal) :
    let cut := (f.natDegree-shift+1)/2
    let R := partialTransform cut (highPart shift f) (highPart shift g)
    R = partialTransform (shift+cut) f g ∧
      shift+childFinal.indices 1620 = (act R f g).1.natDegree ∧
      word childFinal 50 51 = (act R f g).1.leadingCoeff ∧ (act R f g).1 ≠ 0 ∧
      (((-1:ℂ)^(shift*((f.natDegree-shift)+childFinal.indices 1620))*
        word childFinal 52 53^(shift*shift)*(word childFinal 50 51/f.leadingCoeff)^shift)*
        word childFinal 48 49) = prefixWeight (shift+cut) f g ∧
      childFinal.indices 1609 ≤ f.natDegree-shift+1 ∧ childFinal.indices 1609 ≤ f.natDegree+1 := by
  dsimp only
  let cut := (f.natDegree-shift+1)/2
  let R := partialTransform cut (highPart shift f) (highPart shift g)
  have hCut : cut ≤ f.natDegree-shift := by dsimp [cut];omega
  have hHalf : f.natDegree-shift ≤ 2*cut := by dsimp [cut];omega
  have highCut : ((highPart shift f).natDegree+1)/2 = cut := by rw [highPart_natDegree]
  have matrixEq : R = partialTransform (shift+cut) f g :=
    computed_partial_high_exact shift cut f g hOrder hCut hHalf
  have degreeChild : childFinal.indices 1620 = (act R (highPart shift f) (highPart shift g)).1.natDegree := by
    simpa only [highCut] using child.first_degree
  have leadingChild : word childFinal 50 51 = (act R (highPart shift f) (highPart shift g)).1.leadingCoeff := by
    simpa only [highCut] using child.first_leading
  have weightChild : word childFinal 48 49 = prefixWeight cut (highPart shift f) (highPart shift g) := by
    simpa only [highCut] using child.weight
  have determinantChild : (determinant R).coeff 0 = word childFinal 52 53 := by
    have e := congrArg (fun p : Polynomial ℂ => p.coeff 0) child.determinant
    simpa only [highCut,coeff_C_zero] using e
  obtain ⟨degreeFull,leadingFull,nonzeroFull⟩ :=
    computed_partial_first_leading_stable shift cut f g hf hShift hOrder hCut hHalf
  have weightFull := computed_prefixWeight_high_lift shift cut f g hf hShift hOrder hCut hHalf
  have countChild : childFinal.indices 1609 ≤ f.natDegree-shift+1 := by
    simpa only [highPart_natDegree] using child.count_le_rank
  refine ⟨matrixEq,?_,leadingChild.trans leadingFull.symm,nonzeroFull,?_,countChild,?_⟩
  · rw [degreeChild]
    exact degreeFull.symm
  · rw [degreeChild,leadingChild,weightChild,←determinantChild,←highPart_leading shift f hShift]
    simpa only [highPart_natDegree] using weightFull.symm
  · exact countChild.trans (by omega)

end NLAPolynomialHalfGcdChildSemantics
end
