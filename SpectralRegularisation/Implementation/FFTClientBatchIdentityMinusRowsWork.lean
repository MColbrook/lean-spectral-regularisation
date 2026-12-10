module

/- Attributed higher-client port of BatchIdentityMinusRowsWork; original guarded source
SHA256 59f25b711c47ce8d35aacce0cb833431f70f0b352efd4ae153488c69c51d94f4. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusColumnsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusRows
open DeterministicSpectralRegularisation
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData
open NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusInvariant NLAFFTClientBatchIdentityMinusControl
open NLAFFTClientBatchIdentityMinusColumns

theorem rows_execute (initial : MachineState) (N k T A : ℕ)
    (hA : T+2*(N+1)*k*k≤A) (remaining : ℕ) :
    ∀row s,row+remaining=k → s.pc=address 1 → RowReady N k T A row s →
    Invariant initial N k T A (row*k) s →
    ∃ticks final,execute batchProgram ticks s=some final ∧
      ticks≤remaining*(k*(47*N+58)+6)+1 ∧ final.pc=address 10 ∧
      RowReady N k T A k final ∧ Invariant initial N k T A (k*k) final := by
  induction remaining with
  | zero =>
    intro row s hcount hp hc hv
    have hrow : row=k:=by omega
    subst row
    let final : MachineState:={s with pc:=address 10}
    refine ⟨1,final,?_,by simp,rfl,row_at_pc N k T A k _ s hc,
      invariant_at_pc initial N k T A _ _ s hv⟩
    have h:=row_guard s hp
    simpa [hc.row_eq,hc.size_eq,final] using h
  | succ remaining ih =>
    intro row s hcount hp hc hv
    have hrow : row < k:=by omega
    let entered : MachineState:={s with pc:=address 2}
    have hguard : execute batchProgram 1 s=some entered := by
      have h:=row_guard s hp
      simpa [hc.row_eq,hc.size_eq,hrow,entered] using h
    have hc0:=row_at_pc N k T A row (address 2) s hc
    have hv0:=invariant_at_pc initial N k T A _ (address 2) s hv
    let cols:=prepared 2 3 rowAssignments entered
    have hSetup : execute batchProgram 2 entered=some cols :=
      setup_execution 2 3 rowAssignments (by decide) rfl entered rfl
    have hcCols:=row_ready N k T A row entered hc0
    have hvCols : Invariant initial N k T A (row*k+0) cols := by
      have h:=invariant_prepared initial N k T A _ 2 3 entered hv0 rowAssignments
        (Or.inr (Or.inl rfl))
      simpa using h
    obtain ⟨tc,mid,he,hColBound,hpMid,hcMid,hvMid⟩:=
      columns_execute initial N k T A row hrow hA k 0 cols (by omega)
        (prepared_pc 2 3 rowAssignments entered) hcCols hvCols
    let next:=prepared 9 1 nextRowAssignments mid
    have hNext : execute batchProgram 2 mid=some next :=
      setup_execution 9 1 nextRowAssignments (by decide) rfl mid hpMid
    have hcNext:=next_row_ready N k T A row mid hcMid
    have hvNext : Invariant initial N k T A ((row+1)*k) next := by
      have h:=invariant_prepared initial N k T A _ 9 1 mid hvMid nextRowAssignments
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      simpa [Nat.add_mul] using h
    obtain ⟨tf,final,hf,hRecBound,hpc,hCache,hInv⟩:=ih (row+1) next (by omega)
      (prepared_pc 9 1 nextRowAssignments mid) hcNext hvNext
    refine ⟨1+(2+(tc+(2+tf))),final,?_,?_,hpc,hCache,hInv⟩
    · rw [execute_add,hguard,Option.bind_some,
        execute_add,hSetup,Option.bind_some,
        execute_add,he,Option.bind_some,
        execute_add,hNext,Option.bind_some]
      exact hf
    · nlinarith

end NLAFFTClientBatchIdentityMinusRows
