module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchControl
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls

theorem guard_fetch (column : Bool) : (batchProgram column)[address column 2]?=
    some (.indexBranchLT 56007 56001 (address column 3) (address column 8)) := by
  cases column <;> rfl

theorem guard (column : Bool) (s : MachineState) (hp : s.pc=address column 2) :
    execute (batchProgram column) 1 s=some
      {s with pc:=if s.indices 56007<s.indices 56001 then address column 3
        else address column 8} := by
  by_cases h : s.indices 56007<s.indices 56001 <;>
    simp [execute,step,hp,guard_fetch,h]

theorem callResult_pc (column : Bool) (b next : ℕ) (s : MachineState) :
    (callResult column b next s).pc=address column next := rfl

theorem callResult_memory (column : Bool) (b next : ℕ) (s : MachineState) :
    (callResult column b next s).memory=s.memory := rfl

theorem callResult_indices (column : Bool) (b next : ℕ) (s : MachineState) :
    (callResult column b next s).indices=s.indices := rfl

theorem callResult_reals (column : Bool) (b next : ℕ) (s : MachineState) :
    (callResult column b next s).registers=s.registers := rfl

end NLASelectedCofactorBatchControl
