module

public import SpectralRegularisation.Implementation.GeneralRectangularProductEntryWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductTransitionsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAGeneralRectangularProductColumns
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAGeneralRectangularProductProgram NLAGeneralRectangularProductCalls
open NLAGeneralRectangularProductData NLAGeneralRectangularProductMetadata
open NLAGeneralRectangularProductControl NLAGeneralRectangularProductInvariant
open NLAGeneralRectangularProductTransitions NLAGeneralRectangularProductEntry

theorem columns_execute (initial : MachineState) (m n k K L B row : ℕ)
    (hr : row < m) (hK : K+2*m*k≤B) (hL : L+2*k*n≤B) (remaining : ℕ) :
    ∀col s, col+remaining=n → s.pc=address 3 →
    ColumnReady m n k K L B row col s →
    Accumulated initial m n k K L B (row*n+col) s →
    ∃final, execute matrixProgram (remaining*(18*k+24)+1) s=some final ∧
      final.pc=address 7 ∧ ColumnReady m n k K L B row n final ∧
      Accumulated initial m n k K L B (row*n+n) final := by
  induction remaining with
  | zero =>
    intro col s hcount hp hc ha
    have hcol : col=n := by omega
    subst col
    let final : MachineState:={s with pc:=address 7}
    refine ⟨final,?_,rfl,column_at_pc m n k K L B row n _ s hc,
      accumulated_at_pc initial m n k K L B _ _ s ha⟩
    have h:=column_guard s hp
    simpa [hc.column_eq,hc.n_eq,final] using h
  | succ remaining ih =>
    intro col s hcount hp hc ha
    have hcol : col < n := by omega
    let entered : MachineState:={s with pc:=address 4}
    have hguard : execute matrixProgram 1 s=some entered := by
      have h:=column_guard s hp
      simpa [hc.column_eq,hc.n_eq,hcol,entered] using h
    have hc0:=column_at_pc m n k K L B row col (address 4) s hc
    have ha0:=accumulated_at_pc initial m n k K L B _ (address 4) s ha
    obtain ⟨mid,he,hpMid,hcMid,haMid⟩:=
      entry_execute initial entered m n k K L B row col rfl hc0 ha0 hr hcol hK hL
    let next:=prepared 6 3 columnAssignments mid
    have hAdvance : execute matrixProgram 4 mid=some next :=
      setup_execution 6 3 columnAssignments (by decide) rfl mid hpMid
    have hcNext:=column_ready m n k K L B row col mid hcMid
    have haNext : Accumulated initial m n k K L B (row*n+(col+1)) next := by
      have h:=accumulated_prepared initial m n k K L B _ 6 3 mid haMid
        columnAssignments (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simpa [Nat.add_assoc] using h
    obtain ⟨final,hf,hpf,hcf,haf⟩:=ih (col+1) next (by omega)
      (prepared_pc 6 3 columnAssignments mid) hcNext haNext
    refine ⟨final,?_,hpf,hcf,haf⟩
    rw [show (remaining+1)*(18*k+24)+1=
      1+(18*k+19+(4+(remaining*(18*k+24)+1))) by ring,
      execute_add,hguard,Option.bind_some,
      execute_add,he,Option.bind_some,
      execute_add,hAdvance,Option.bind_some]
    exact hf

end NLAGeneralRectangularProductColumns
