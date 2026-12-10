module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation

/-- The source gather/scale leaves each resident QR table pointer and
real parameter untouched. Only the published precision and source pointer
can change among indices at or above the QR dimension port. -/
theorem column_table_ports {left : Bool} {t : ℕ} {s f : MachineState}
    (ex : execute (columnProgram left) t s=some f) :
    (∀ j, 178100 ≤ j → j≠178103 → j≠178120 → f.indices j=s.indices j) ∧
    (∀ j, 178100 ≤ j → f.registers j=s.registers j) := by
  constructor
  · intro j above distinct other
    by_cases high : 178121≤j
    · have safe : programIndexWritesBelow (columnProgram left) 178121 := by
        cases left <;> unfold programIndexWritesBelow <;> decide
      exact execute_keeps_large_indices _ _ _ _ _ safe ex j high
    · have small : j≤178120:=by omega
      have safe : programKeepsIndex (columnProgram left) j:=by
        interval_cases j <;> first | contradiction | (cases left <;> unfold programKeepsIndex <;> decide)
      exact execute_keeps_index _ _ _ _ _ safe ex
  · have safe : NLARealRegisterFrames.programRealWritesBelow (columnProgram left) 178100:=by
      cases left <;> unfold NLARealRegisterFrames.programRealWritesBelow <;> decide
    exact NLARealRegisterFrames.execute_keeps_large_reals _ _ _ _ _ safe ex

end NLARootBatch.ReferenceTransport
end
