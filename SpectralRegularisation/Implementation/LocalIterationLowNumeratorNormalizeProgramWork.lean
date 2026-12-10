module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoreWork
public import SpectralRegularisation.Implementation.VectorNormalizationRootWork

@[expose] public section

/-! Actual positive-residual normalization arguments and physical stores
for its produced squared flag and reconstructed diagonal coefficient.
The positive guard and all factor meanings remain caller obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorNormalizeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def normalizeAssignments : List Assignment := [
  .add 59000 119000 119093,.add 59001 119028 119093,.literal 59002 1,.add 59600 119029 119093]

def squareAssignments : List Assignment := [
  .add 59000 119000 119093,.add 59001 119029 119093,.literal 59002 1]

def storeProgram : Program := [
  .indexAdd 119042 119022 119016 1,
  .indexMul 119043 119016 119095 2,
  .indexAdd 119043 119024 119043 3,
  .indexAdd 119044 119043 119094 4,
  .mul 80 70 78 5,.literal 82 0 6,
  .write 119042 64 7,.write 119043 80 8,.write 119044 82 9,.halt]

theorem assignment_lengths : normalizeAssignments.length=4 ∧ squareAssignments.length=3 := ⟨rfl,rfl⟩

end NLALocalIterationLowNumeratorNormalizeProgram
end
