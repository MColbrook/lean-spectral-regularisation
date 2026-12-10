module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode

def momentCellArguments : List Assignment := [
  .literal 185216 0,.literal 185217 1,.literal 185218 2,
  .mul 185210 185200 185208,.add 185210 185210 185207,
  .mul 185210 185210 185218,.add 185211 185201 185210,
  .add 185212 185211 185217,.mul 185213 185205 185203,
  .add 185213 185213 185206,.mul 185213 185213 185218,
  .add 185214 185204 185213,.add 185215 185214 185217]

def momentCellSource (a : MachineState) : ℕ :=
  a.indices 185201+2*(a.indices 185200*a.indices 185208+a.indices 185207)
def momentCellDestination (a : MachineState) : ℕ :=
  a.indices 185204+2*(a.indices 185205*a.indices 185203+a.indices 185206)

/-- Natural address arithmetic for an arbitrary indexed submatrix of the
column-major Gram cache, without padding each block to a full square. -/
theorem moment_cell_addresses (a : MachineState) :
    (run momentCellArguments a).indices 185211=momentCellSource a ∧
    (run momentCellArguments a).indices 185212=momentCellSource a+1 ∧
    (run momentCellArguments a).indices 185214=momentCellDestination a ∧
    (run momentCellArguments a).indices 185215=momentCellDestination a+1 ∧
    (run momentCellArguments a).memory=a.memory ∧
    (run momentCellArguments a).registers=a.registers := by
  simp [momentCellArguments,momentCellSource,momentCellDestination,
    run,applyAssignment,destination,value,Nat.mul_comm]

theorem moment_cell_arguments_frame (a : MachineState) (k : ℕ)
    (outside : k<185210 ∨ 185219≤k) :
    (run momentCellArguments a).indices k=a.indices k := by
  apply run_index_outside
  intro instruction member equal
  have all : momentCellArguments.all (fun q => decide (185210≤destination q ∧ destination q<185219))=true := by decide +kernel
  have bound := of_decide_eq_true ((List.all_eq_true.mp all) instruction member)
  omega

end NLARootBatch.MomentConstruction
end
