module

public import SpectralRegularisation.Implementation.IndividualCoordinateFloorWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Literal exact physical Frobenius threshold producer. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation
def thresholdProgram : Program := [
  .indexLiteral 110100 2 1,
  .indexMul 110101 110000 110000 2,
  .indexMul 110101 110100 110101 3,
  .indexLiteral 110102 0 4,
  .indexLiteral 110103 1 5,
  .indexAdd 110104 110001 110102 6,
  .indexAdd 110105 110002 110102 7,
  .literal 0 0 8,
  .indexBranchLT 110102 110101 9 18,
  .read 1 110104 10,
  .read 2 110105 11,
  .mul 1 1 1 12,
  .mul 2 2 2 13,
  .add 0 0 1 14,
  .add 0 0 2 15,
  .indexAdd 110104 110104 110103 16,
  .indexAdd 110105 110105 110103 17,
  .indexAdd 110102 110102 110103 8,
  .literal 1 1 19,
  .add 0 0 1 20,
  .indexToReal 2 110000 21,
  .mul 3 2 2 22,
  .mul 3 3 2 23,
  .literal 4 100 24,
  .mul 3 3 4 25,
  .mul 3 3 0 26,
  .div 190 1 3 27,
  .halt]


theorem thresholdProgram_length : thresholdProgram.length=28 := by rfl

end NLAIndividualCoordinateThreshold
end
