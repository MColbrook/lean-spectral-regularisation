module

public import SpectralRegularisation.Implementation.BatchedCoreTwoProductDataWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

/-! Changing only the program counter preserves the ordinary input ABI.
This is a proof-local relocation lemma, not a runtime instruction. -/
namespace NLABatchedCoreInputState
open DeterministicSpectralRegularisation

theorem core_inputs_pc (L : NLABatchedCoreTwoProductData.Layout) (s : MachineState)
    (h : NLABatchedCoreTwoProductData.Inputs L s) (pc : ℕ) :
    NLABatchedCoreTwoProductData.Inputs L {s with pc:=pc} :=
  ⟨h.order_eq,h.alpha_eq,h.beta_eq,h.channels_eq,h.precision_eq,h.weightCount_eq,
    h.outputCount_eq,h.shift_eq,h.mode_eq,h.weights_eq,h.left_eq,h.right_eq,
    h.output_eq,h.buffer_eq,h.arena_eq⟩

theorem window_inputs_pc (L : NLABatchedPolynomialWindowData.Layout) (s : MachineState)
    (h : NLABatchedPolynomialWindowData.Inputs L s) (pc : ℕ) :
    NLABatchedPolynomialWindowData.Inputs L {s with pc:=pc} :=
  ⟨h.outRows,h.sourceRows,h.sourceCols,h.sourceCount,h.outCount,h.rowStart,h.colStart,
    h.rowStride,h.colStride,h.rowCap,h.outCols,h.shift,h.source,h.output⟩

end NLABatchedCoreInputState
