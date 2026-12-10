module

public import SpectralRegularisation.Implementation.IndividualCoordinateFloorWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Literal exact in-place/disjoint complex floor and conjugation map. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateMap
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLAIndividualCoordinateAdjustment

def mapValue (theta sigma : ℝ) (z : ℂ) : ℂ :=
  if Complex.normSq z < theta^2 then (theta:ℂ) else ⟨z.re,sigma*z.im⟩

def mapProgram : Program := [
  .indexLiteral 110210 0 1,
  .indexLiteral 110211 1 2,
  .indexAdd 110213 110201 110210 3,
  .indexAdd 110214 110202 110210 4,
  .indexBranchLT 110210 110200 5 23,
  .read 0 110213 6,
  .indexAdd 110213 110213 110211 7,
  .read 1 110213 8,
  .indexAdd 110213 110213 110211 9,
  .mul 2 0 0 10,
  .mul 3 1 1 11,
  .add 2 2 3 12,
  .mul 3 190 190 13,
  .branchLT 2 3 14 16,
  .copy 4 190 15,
  .literal 5 0 18,
  .copy 4 0 17,
  .mul 5 191 1 18,
  .write 110214 4 19,
  .indexAdd 110214 110214 110211 20,
  .write 110214 5 21,
  .indexAdd 110214 110214 110211 22,
  .indexAdd 110210 110210 110211 4,
  .halt]


theorem mapProgram_length : mapProgram.length=24 := by rfl

theorem mapValue_floor (theta : ℝ) (z : ℂ) : mapValue theta 1 z=coordinateFloor theta z := by
  by_cases hSmall : Complex.normSq z<theta^2
  · simp only [mapValue,coordinateFloor,if_pos hSmall]
  · simp only [mapValue,coordinateFloor,if_neg hSmall]
    apply Complex.ext <;> simp

theorem mapValue_conjugate (z : ℂ) : mapValue 0 (-1) z=star z := by
  have hNo : ¬Complex.normSq z<(0:ℝ)^2 := by
    nlinarith only [Complex.normSq_nonneg z]
  rw [mapValue,if_neg hNo]
  apply Complex.ext <;> simp

end NLAIndividualCoordinateMap
end
