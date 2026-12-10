module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalPencilPointersWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalPencilColumnsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalPencilScalarsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalGainSourcePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather
theorem panel_signs_pencil_indices {a f:MachineState} {t:ℕ} (ex:execute originalTableSigns t a=some f) (i:ℕ) (hi:i∈heldPencilIndices):
  f.indices i=a.indices i:=by
  by_cases hk:i∈[91010,130800,130801,130802,131141,131202]
  · exact old_sign_pencil_pointers ex i hk
  · exact old_sign_pencil_columns ex i (by simp [heldPencilIndices] at hi hk ⊢;omega)
theorem panel_signs_pencil_reals {a f:MachineState} {t:ℕ} (ex:execute originalTableSigns t a=some f) (i:ℕ) (hi:i∈heldPencilReals):
  f.registers i=a.registers i:=old_sign_pencil_scalars ex i hi
end NLARootBatch.Packed
end
