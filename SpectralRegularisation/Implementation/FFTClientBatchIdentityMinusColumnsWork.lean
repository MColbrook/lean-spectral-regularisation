module

/- Attributed higher-client port of BatchIdentityMinusColumnsWork; original guarded source
SHA256 89537b1a860b07e3b2ab2caaa07ab31cc4e2b1d8e1d7572b251a0961cbfac7f2. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusColumns
open DeterministicSpectralRegularisation
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData
open NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusEntry
open NLAFFTClientBatchIdentityMinusInvariant NLAFFTClientBatchIdentityMinusControl

theorem columns_execute (initial : MachineState) (N k T A row : ℕ)
    (hr : row < k) (hA : T+2*(N+1)*k*k≤A) (remaining : ℕ) :
    ∀col s,col+remaining=k → s.pc=address 3 → ColumnReady N k T A row col s →
    Invariant initial N k T A (row*k+col) s →
    ∃ticks final,execute batchProgram ticks s=some final ∧
      ticks≤remaining*(47*N+58)+1 ∧ final.pc=address 9 ∧
      ColumnReady N k T A row k final ∧ Invariant initial N k T A (row*k+k) final := by
  induction remaining with
  | zero =>
    intro col s hcount hp hc hv
    have hcol : col=k:=by omega
    subst col
    let final : MachineState:={s with pc:=address 9}
    refine ⟨1,final,?_,by simp,rfl,column_at_pc N k T A row k _ s hc,
      invariant_at_pc initial N k T A _ _ s hv⟩
    have h:=column_guard s hp
    simpa [hc.column_eq,hc.size_eq,final] using h
  | succ remaining ih =>
    intro col s hcount hp hc hv
    have hcol : col < k:=by omega
    let entered : MachineState:={s with pc:=address 4}
    have hguard : execute batchProgram 1 s=some entered := by
      have h:=column_guard s hp
      simpa [hc.column_eq,hc.size_eq,hcol,entered] using h
    have hc0:=column_at_pc N k T A row col (address 4) s hc
    have hv0:=invariant_at_pc initial N k T A _ (address 4) s hv
    obtain ⟨te,mid,hE⟩:=entry_execute N k T A row col entered rfl hc0 hr hcol hA
    have hvMid:=invariant_entry initial N k T A row col te entered mid hv0 hE hr hcol
    let next:=prepared 8 3 columnAssignments mid
    have hAdvance : execute batchProgram 2 mid=some next :=
      setup_execution 8 3 columnAssignments (by decide) rfl mid hE.pc
    have hcNext:=column_ready N k T A row col mid hE.cache
    have hvNext : Invariant initial N k T A (row*k+(col+1)) next := by
      have h:=invariant_prepared initial N k T A _ 8 3 mid hvMid columnAssignments
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simpa [Nat.add_assoc] using h
    obtain ⟨tf,final,hf,hBound,hpc,hCache,hInv⟩:=ih (col+1) next (by omega)
      (prepared_pc 8 3 columnAssignments mid) hcNext hvNext
    refine ⟨1+(te+(2+tf)),final,?_,?_,hpc,hCache,hInv⟩
    · rw [execute_add,hguard,Option.bind_some,
        execute_add,hE.execution,Option.bind_some,
        execute_add,hAdvance,Option.bind_some]
      exact hf
    · have heBound:=hE.clock
      nlinarith

end NLAFFTClientBatchIdentityMinusColumns
