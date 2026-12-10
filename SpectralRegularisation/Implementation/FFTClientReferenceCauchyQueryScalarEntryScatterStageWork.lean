module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryScatterStageWork; original source SHA256
040646c24725de0ff3c7400d8ef8b235a53bc371767f1469b5d5f8c2ebca4c29. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryScatterCallWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

theorem matrix_span_before_scratch (n k r B : ℕ) : B+2*samples r*k*k≤scratch n k r B := by
  have hh:=complete_matrices_before_values n k r B
  have hs:=stable_evaluations_before_scratch n k r B
  have hg:=gather_sources_before_scratch n k r B
  calc
    _ = B+2*(samples r*k*k) := by ring
    _ ≤ p0Base n k r B := hh
    _ ≤ evaluationBase n k r B := by omega
    _ ≤ scratch n k r B := by omega

theorem first_scatter_correct (radix n k r row column lambda left right B values : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 7)
    (h : Geometry n k r row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) (hOutput : initial.indices 16=values)
    (hLower : scratch n k r B≤values) :
    ∃ ticks final,ScatterOutput radix 9 n k r row column lambda left right B values ticks initial final := by
  apply scatter_call_correct radix 7 8 9 n k r row column lambda left right B values
    firstScatterAssignments (Or.inl rfl) (by decide) (by decide) rfl rfl initial hp h hRow hColumn
  · exact Or.inr ((matrix_span_before_scratch n k r B).trans hLower)
  · simp [firstScatterAssignments,run,applyAssignment,destination,value,h.samplesArg,h.kArg,
      h.rowArg,h.columnArg,h.baseArg,h.zero,hOutput]

theorem second_scatter_correct (radix n k r row column lambda left right B : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 11)
    (h : Geometry n k r row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) :
    ∃ ticks final,ScatterOutput radix 13 n k r row column lambda left right B (scratch n k r B) ticks initial final := by
  apply scatter_call_correct radix 11 12 13 n k r row column lambda left right B (scratch n k r B)
    secondScatterAssignments (Or.inr rfl) (by decide) (by decide) rfl rfl initial hp h hRow hColumn
  · exact Or.inr (matrix_span_before_scratch n k r B)
  · simp [secondScatterAssignments,run,applyAssignment,destination,value,h.samplesArg,h.kArg,
      h.rowArg,h.columnArg,h.baseArg,h.zero,h.scratchArg]

theorem matrix_entry_stride (k row column j : ℕ) :
    NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j=(row*k+column)+j*(k*k) := by
  unfold NLAReferenceCauchyPencilEntry.matrixEntryIndex
  ring

end NLAFFTClientReferenceCauchyQueryScalarEntry
