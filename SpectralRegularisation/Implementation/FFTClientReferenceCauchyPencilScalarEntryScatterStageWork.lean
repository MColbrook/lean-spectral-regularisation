module

/- Attributed higher-client port of ReferenceCauchyPencilScalarEntryScatterStageWork;
original guarded source SHA256
2a15cbad6e4c8819c1fe9a45eb2d1d0418466329b7135198faba217c73bb4e98. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryScatterCallWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAReferenceCauchyPencilLayout

theorem matrix_span_before_scratch (n k B : ℕ) : B+2*samples n*k*k≤scratch n k B := by
  have hh:=complete_matrices_before_values n k B
  have hs:=stable_evaluations_before_scratch n k B
  have hg:=gather_sources_before_scratch n k B
  calc
    _ = B+2*(samples n*k*k) := by ring
    _ ≤ p0Base n k B := hh
    _ ≤ evaluationBase n k B := by omega
    _ ≤ scratch n k B := by omega

theorem first_scatter_correct (radix n k row column lambda left right B values : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 7)
    (h : Geometry n k row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) (hOutput : initial.indices 16=values)
    (hLower : scratch n k B≤values) :
    ∃ ticks final,ScatterOutput radix 9 n k row column lambda left right B values ticks initial final := by
  apply scatter_call_correct radix 7 8 9 n k row column lambda left right B values
    firstScatterAssignments (Or.inl rfl) (by decide) (by decide) rfl rfl initial hp h hRow hColumn
  · exact Or.inr ((matrix_span_before_scratch n k B).trans hLower)
  · simp [firstScatterAssignments,run,applyAssignment,destination,value,h.samplesArg,h.kArg,
      h.rowArg,h.columnArg,h.baseArg,h.zero,hOutput]

theorem second_scatter_correct (radix n k row column lambda left right B : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 11)
    (h : Geometry n k row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) :
    ∃ ticks final,ScatterOutput radix 13 n k row column lambda left right B (scratch n k B) ticks initial final := by
  apply scatter_call_correct radix 11 12 13 n k row column lambda left right B (scratch n k B)
    secondScatterAssignments (Or.inr rfl) (by decide) (by decide) rfl rfl initial hp h hRow hColumn
  · exact Or.inr (matrix_span_before_scratch n k B)
  · simp [secondScatterAssignments,run,applyAssignment,destination,value,h.samplesArg,h.kArg,
      h.rowArg,h.columnArg,h.baseArg,h.zero,h.scratchArg]

theorem matrix_entry_stride (k row column j : ℕ) :
    NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j=(row*k+column)+j*(k*k) := by
  unfold NLAReferenceCauchyPencilEntry.matrixEntryIndex
  ring

end NLAFFTClientReferenceCauchyPencilScalarEntry
