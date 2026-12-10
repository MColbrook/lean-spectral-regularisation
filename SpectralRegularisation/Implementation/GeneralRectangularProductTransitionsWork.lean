module

public import SpectralRegularisation.Implementation.GeneralRectangularProductInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAGeneralRectangularProductTransitions
open DeterministicSpectralRegularisation
open NLAGeneralRectangularProductData NLAGeneralRectangularProductInvariant

theorem row_at_pc (m n k K L B row p : ℕ) (s : MachineState)
    (h : RowReady m n k K L B row s) :
    RowReady m n k K L B row {s with pc:=p} := by
  refine ⟨fixed_high_transfer m n k K L B s _ h.toFixed (fun _ _=>rfl),?_,?_,?_⟩
  · exact h.row_eq
  · exact h.left_eq
  · exact h.output_eq

theorem column_at_pc (m n k K L B row col p : ℕ) (s : MachineState)
    (h : ColumnReady m n k K L B row col s) :
    ColumnReady m n k K L B row col {s with pc:=p} :=
  column_high_transfer m n k K L B row col s _ h (fun _ _=>rfl)

theorem accumulated_at_pc (initial : MachineState) (m n k K L B filled p : ℕ)
    (s : MachineState) (h : Accumulated initial m n k K L B filled s) :
    Accumulated initial m n k K L B filled {s with pc:=p} :=
  accumulated_transfer initial m n k K L B filled s _ h rfl
    (fun _ _=>rfl) (fun _ _=>rfl)

end NLAGeneralRectangularProductTransitions
