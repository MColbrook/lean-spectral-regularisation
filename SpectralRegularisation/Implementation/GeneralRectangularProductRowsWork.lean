module

public import SpectralRegularisation.Implementation.GeneralRectangularProductColumnsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAGeneralRectangularProductRows
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAGeneralRectangularProductProgram NLAGeneralRectangularProductCalls
open NLAGeneralRectangularProductData NLAGeneralRectangularProductMetadata
open NLAGeneralRectangularProductControl NLAGeneralRectangularProductInvariant
open NLAGeneralRectangularProductTransitions NLAGeneralRectangularProductColumns

theorem rows_execute (initial : MachineState) (m n k K L B : ℕ)
    (hK : K+2*m*k≤B) (hL : L+2*k*n≤B) (remaining : ℕ) :
    ∀row s, row+remaining=m → s.pc=address 1 →
    RowReady m n k K L B row s →
    Accumulated initial m n k K L B (row*n) s →
    ∃final, execute matrixProgram (remaining*(n*(18*k+24)+8)+1) s=some final ∧
      final.pc=address 8 ∧ RowReady m n k K L B m final ∧
      Accumulated initial m n k K L B (m*n) final := by
  induction remaining with
  | zero =>
    intro row s hcount hp hc ha
    have hrow : row=m := by omega
    subst row
    let final : MachineState:={s with pc:=address 8}
    refine ⟨final,?_,rfl,row_at_pc m n k K L B m _ s hc,
      accumulated_at_pc initial m n k K L B _ _ s ha⟩
    have h:=row_guard s hp
    simpa [hc.row_eq,hc.m_eq,final] using h
  | succ remaining ih =>
    intro row s hcount hp hc ha
    have hrow : row < m := by omega
    let entered : MachineState:={s with pc:=address 2}
    have hguard : execute matrixProgram 1 s=some entered := by
      have h:=row_guard s hp
      simpa [hc.row_eq,hc.m_eq,hrow,entered] using h
    have hc0:=row_at_pc m n k K L B row (address 2) s hc
    have ha0:=accumulated_at_pc initial m n k K L B _ (address 2) s ha
    let cols:=prepared 2 3 rowAssignments entered
    have hSetup : execute matrixProgram 3 entered=some cols :=
      setup_execution 2 3 rowAssignments (by decide) rfl entered rfl
    have hcCols:=row_ready m n k K L B row entered hc0
    have haCols : Accumulated initial m n k K L B (row*n+0) cols := by
      have h:=accumulated_prepared initial m n k K L B _ 2 3 entered ha0
        rowAssignments (Or.inr (Or.inl rfl))
      simpa using h
    obtain ⟨mid,he,hpMid,hcMid,haMid⟩:=columns_execute initial m n k K L B row
      hrow hK hL n 0 cols (by omega) (prepared_pc 2 3 rowAssignments entered)
      hcCols haCols
    let next:=prepared 7 1 nextRowAssignments mid
    have hNext : execute matrixProgram 3 mid=some next :=
      setup_execution 7 1 nextRowAssignments (by decide) rfl mid hpMid
    have hcNext:=next_row_ready m n k K L B row mid hcMid
    have haNext : Accumulated initial m n k K L B ((row+1)*n) next := by
      have h:=accumulated_prepared initial m n k K L B _ 7 1 mid haMid
        nextRowAssignments (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simpa [Nat.add_mul] using h
    obtain ⟨final,hf,hpf,hcf,haf⟩:=ih (row+1) next (by omega)
      (prepared_pc 7 1 nextRowAssignments mid) hcNext haNext
    refine ⟨final,?_,hpf,hcf,haf⟩
    rw [show (remaining+1)*(n*(18*k+24)+8)+1=
      1+(3+(n*(18*k+24)+1+(3+(remaining*(n*(18*k+24)+8)+1)))) by ring,
      execute_add,hguard,Option.bind_some,
      execute_add,hSetup,Option.bind_some,
      execute_add,he,Option.bind_some,
      execute_add,hNext,Option.bind_some]
    exact hf

end NLAGeneralRectangularProductRows
