module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableColumnLoopWork; original source SHA256
6b3857130c6d5f3584ac6f1d0ae2bdc106761d904f87ec2db9dd8924fddf7d17. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableColumnsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableColumnLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryTableProgram NLAFFTClientReferenceCauchyQueryTableInvariant
open NLAFFTClientReferenceCauchyQueryTableTransitions NLAFFTClientReferenceCauchyQueryTableColumns

theorem column_loop (radix n k r queries row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 6)
    (h : Invariant radix n k r queries lambda left right B (row*k+column) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=column) (hr : row<k) (hc : column≤k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hQueries : queries+2*r≤B)
    (hAway : ∀ j,j<r → ∀ i,i<n → readComplex original.memory queries j≠readComplex original.memory lambda i) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 9 ∧
      Invariant radix n k r queries lambda left right B (row*k+k) original t ∧
      t.indices 43602=row ∧ t.indices 43603=k ∧
      ticks≤(k-column)*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n r+3)+1 := by
  have loop : ∀ remaining column,k=column+remaining → ∀ state : MachineState,
      state.pc=address radix 6 →
      Invariant radix n k r queries lambda left right B (row*k+column) original state →
      state.indices 43602=row → state.indices 43603=column →
      ∃ ticks t,execute (tableProgram radix) ticks state=some t ∧ t.pc=address radix 9 ∧
        Invariant radix n k r queries lambda left right B (row*k+k) original t ∧
        t.indices 43602=row ∧ t.indices 43603=k ∧
        ticks≤remaining*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n r+3)+1 := by
    intro remaining
    induction remaining with
    | zero =>
      intro column hk state hpc hs hrow hcol
      have heq : column=k := by omega
      have hcolK : state.indices 43603=k:=hcol.trans heq
      have hsK : Invariant radix n k r queries lambda left right B (row*k+k) original state := by
        simpa only [heq] using hs
      exact ⟨1,{state with pc:=address radix 9},column_exit radix n k r queries lambda left right B state hpc hs.cache hcolK,
        rfl,pc_transfer radix n k r queries lambda left right B (row*k+k) (address radix 9) original state hsK,
        hrow,hcolK,by omega⟩
    | succ remaining ih =>
      intro column hk state hpc hs hrow hcol
      have hcolumn : column<k := by omega
      obtain ⟨tc,a,he,hpcA,ha,har,hac,htc⟩:=column_step radix n k r queries row column lambda left right B
        hRadix original state hpc hs hrow hcol hr hcolumn hLambda hLeft hRight hQueries hAway
      obtain ⟨ts,b,hRun,hpcB,hb,hbr,hbc,hts⟩:=ih (column+1) (by omega) a hpcA ha har hac
      refine ⟨tc+ts,b,?_,hpcB,hb,hbr,hbc,?_⟩
      · rw [execute_add,he,Option.bind_some];exact hRun
      · nlinarith
  exact loop (k-column) column (by omega) s hp h hRow hCol

end NLAFFTClientReferenceCauchyQueryTableColumnLoop
