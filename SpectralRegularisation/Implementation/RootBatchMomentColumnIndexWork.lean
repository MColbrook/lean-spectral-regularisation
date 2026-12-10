module

public import SpectralRegularisation.Implementation.RootBatchMomentPairReadOnlyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def momentColumnState (a : MachineState) (i : ℕ) : MachineState :=
  {a with indices:=Function.update a.indices 192406 i}
def momentColumnAddress (a : MachineState) (i : ℕ) := pairMomentAddress (momentColumnState a i)
theorem moment_column_address (a : MachineState) (i : ℕ) :
    momentColumnAddress a i=a.indices 192100+
      2*((((a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408)+i)*
        a.indices 192101+coarseMomentFeatureId a) := by
  simp [momentColumnAddress,momentColumnState,pairMomentAddress,fineMomentFeatureId,
    coarseMomentFeatureId,Function.update_apply]
theorem moment_column_address_separated (a : MachineState) (i j : ℕ)
    (positive : 0<a.indices 192101) (less : i<j) :
    momentColumnAddress a i+2≤momentColumnAddress a j := by
  rw [moment_column_address,moment_column_address]
  have bound:=Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left less
    ((a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408)) positive
  omega
theorem moment_column_address_live (a : MachineState) (q i : ℕ)
    (inside : i<q)
    (rows : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+q≤a.indices 192101)
    (column : coarseMomentFeatureId a<a.indices 192101)
    (arena : a.indices 192100+2*(a.indices 192101)^2≤a.indices 31) :
    momentColumnAddress a i+2≤a.indices 31 := by
  rw [moment_column_address]
  have row : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+i+1≤a.indices 192101 := by omega
  have upper:=Nat.mul_le_mul_right (a.indices 192101) row
  nlinarith [column]
theorem moment_column_address_in_arena (a : MachineState) (q i : ℕ)
    (inside : i<q)
    (rows : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+q≤a.indices 192101)
    (column : coarseMomentFeatureId a<a.indices 192101) :
    a.indices 192100≤momentColumnAddress a i ∧
      momentColumnAddress a i+2≤a.indices 192100+2*(a.indices 192101)^2 := by
  rw [moment_column_address]
  have row : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+i+1≤a.indices 192101 := by omega
  have upper:=Nat.mul_le_mul_right (a.indices 192101) row
  constructor
  · exact Nat.le_add_right _ _
  · nlinarith [column]
#print axioms moment_column_address
#print axioms moment_column_address_separated
#print axioms moment_column_address_live
#print axioms moment_column_address_in_arena
end NLARootBatch.MomentConstruction
end
