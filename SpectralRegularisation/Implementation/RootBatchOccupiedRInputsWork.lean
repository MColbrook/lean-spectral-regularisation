module

public import SpectralRegularisation.Implementation.RootBatchOccupiedRFreshPreparationWork
public import SpectralRegularisation.Implementation.RootBatchFreezeRDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchTwoDescriptorArenasWork
public import SpectralRegularisation.Implementation.RootBatchResidentRTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- The genuine metadata row and live row-major R needed by one cache step.
No encoded mesh, radix or resident table is an input requirement. -/
structure OccupiedRInputs {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels))
    (left : Bool) (R : ℕ → ℕ → ℂ) (a : MachineState) : Prop where
  positive : 2 ≤ n
  current : a.indices 181220 = g.val
  dimension : a.indices 133020 = n
  row : StoredRun levels (a.indices 180013) g a.memory
  rows : height levels g ≤ n
  width : runStart levels g+groupSize levels g ≤ n
  live : a.indices (rowMajorRPort left)+2*(n*n) ≤ a.indices 31
  budget : (2*n)^4 ≤ 2^(2^groupLevel levels g)
  input : ∀ i<height levels g, ∀ j<groupSize levels g,
    NLAPolynomialDegree.readComplex a.memory (a.indices (rowMajorRPort left))
      (i*n+runStart levels g+j) = R i (runStart levels g+j)
  bound : ∀ i<height levels g, ∀ j<groupSize levels g, ‖R i (runStart levels g+j)‖ ≤ 4
  floorLive : a.indices 183049 ≤ a.indices 31
  recordLow : a.indices (descriptorArenaPort left)+21*(g.val+1) ≤ a.indices 183049

def occupiedRBodyPrice {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels)) :=
  directoryReadUpper levels g+residentRUpper (height levels g) (groupSize levels g) (2^groupLevel levels g)+73

end NLARootBatch.TriangularPreparation
end
