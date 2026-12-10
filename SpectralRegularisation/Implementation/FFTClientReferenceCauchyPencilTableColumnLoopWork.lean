module

/- Attributed higher-client port of ReferenceCauchyPencilTableColumnLoopWork; original
guarded source SHA256 eca2e4dd0ba7b45d56851dd1a098cfad2191b6d7e533ba5c5a78738a8d192971.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableColumnsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableColumnLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableInvariant
open NLAFFTClientReferenceCauchyPencilTableTransitions NLAFFTClientReferenceCauchyPencilTableColumns

theorem column_loop (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 6)
    (h : Invariant radix n k lambda left right B (row*k+column) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=column) (hr : row<k) (hc : column≤k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex original.memory lambda i‖≤2) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 9 ∧
      Invariant radix n k lambda left right B (row*k+k) original t ∧
      t.indices 43602=row ∧ t.indices 43603=k ∧
      ticks≤(k-column)*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3)+1 := by
  have loop : ∀ remaining column,k=column+remaining → ∀ state : MachineState,
      state.pc=address radix 6 →
      Invariant radix n k lambda left right B (row*k+column) original state →
      state.indices 43602=row → state.indices 43603=column →
      ∃ ticks t,execute (tableProgram radix) ticks state=some t ∧ t.pc=address radix 9 ∧
        Invariant radix n k lambda left right B (row*k+k) original t ∧
        t.indices 43602=row ∧ t.indices 43603=k ∧
        ticks≤remaining*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3)+1 := by
    intro remaining
    induction remaining with
    | zero =>
      intro column hk state hpc hs hrow hcol
      have heq : column=k := by omega
      have hcolK : state.indices 43603=k:=hcol.trans heq
      have hsK : Invariant radix n k lambda left right B (row*k+k) original state := by
        simpa only [heq] using hs
      exact ⟨1,{state with pc:=address radix 9},column_exit radix n k lambda left right B state hpc hs.cache hcolK,
        rfl,pc_transfer radix n k lambda left right B (row*k+k) (address radix 9) original state hsK,
        hrow,hcolK,by omega⟩
    | succ remaining ih =>
      intro column hk state hpc hs hrow hcol
      have hcolumn : column<k := by omega
      obtain ⟨tc,a,he,hpcA,ha,har,hac,htc⟩:=column_step radix n k row column lambda left right B
        hRadix original state hpc hs hrow hcol hr hcolumn hLambda hLeft hRight hNorm
      obtain ⟨ts,b,hRun,hpcB,hb,hbr,hbc,hts⟩:=ih (column+1) (by omega) a hpcA ha har hac
      refine ⟨tc+ts,b,?_,hpcB,hb,hbr,hbc,?_⟩
      · rw [execute_add,he,Option.bind_some];exact hRun
      · nlinarith
  exact loop (k-column) column (by omega) s hp h hRow hCol

end NLAFFTClientReferenceCauchyPencilTableColumnLoop
