module

/- Attributed source port of BatchedCoreInputStateWork; original pinned source SHA256 896af8409f58f6ab65df5efbde00f194b3280e1dc584e00b859849bede520e58. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductDataWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowDataWork

@[expose] public section

/-! Changing only the program counter preserves the ordinary input ABI.
This is a proof-local relocation lemma, not a runtime instruction. -/
namespace NLAFFTClientBatchedCoreInputState
open DeterministicSpectralRegularisation

theorem core_inputs_pc (L : NLAFFTClientBatchedCoreTwoProductData.Layout) (s : MachineState)
    (h : NLAFFTClientBatchedCoreTwoProductData.Inputs L s) (pc : ℕ) :
    NLAFFTClientBatchedCoreTwoProductData.Inputs L {s with pc:=pc} :=
  ⟨h.order_eq,h.alpha_eq,h.beta_eq,h.channels_eq,h.precision_eq,h.weightCount_eq,
    h.outputCount_eq,h.shift_eq,h.mode_eq,h.weights_eq,h.left_eq,h.right_eq,
    h.output_eq,h.buffer_eq,h.arena_eq⟩

theorem window_inputs_pc (L : NLABatchedPolynomialWindowData.Layout) (s : MachineState)
    (h : NLABatchedPolynomialWindowData.Inputs L s) (pc : ℕ) :
    NLABatchedPolynomialWindowData.Inputs L {s with pc:=pc} :=
  ⟨h.outRows,h.sourceRows,h.sourceCols,h.sourceCount,h.outCount,h.rowStart,h.colStart,
    h.rowStride,h.colStride,h.rowCap,h.outCols,h.shift,h.source,h.output⟩

end NLAFFTClientBatchedCoreInputState
