module

/- Attributed higher-client port of OrdinaryRectangularProductTransitionsWork; original
guarded source SHA256 db95741ffc275c2e049a8de9ec14a822ee1fdae3368b555ab420b643b851b56a.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductTransitions
open DeterministicSpectralRegularisation
open NLAFFTClientOrdinaryRectangularProductData NLAFFTClientOrdinaryRectangularProductInvariant

theorem row_at_pc (n k K L B row p : ℕ) (s : MachineState)
    (h : RowReady n k K L B row s) :
    RowReady n k K L B row {s with pc:=p} := by
  refine ⟨fixed_high_transfer n k K L B s _ h.toFixed (fun _ _=>rfl),?_,?_,?_⟩
  · exact h.row_eq
  · exact h.left_eq
  · exact h.output_eq

theorem column_at_pc (n k K L B row col p : ℕ) (s : MachineState)
    (h : ColumnReady n k K L B row col s) :
    ColumnReady n k K L B row col {s with pc:=p} :=
  column_high_transfer n k K L B row col s _ h (fun _ _=>rfl)

theorem accumulated_at_pc (initial : MachineState) (n k K L B filled p : ℕ)
    (s : MachineState) (h : Accumulated initial n k K L B filled s) :
    Accumulated initial n k K L B filled {s with pc:=p} :=
  accumulated_transfer initial n k K L B filled s _ h rfl
    (fun _ _=>rfl) (fun _ _=>rfl)

end NLAFFTClientOrdinaryRectangularProductTransitions
