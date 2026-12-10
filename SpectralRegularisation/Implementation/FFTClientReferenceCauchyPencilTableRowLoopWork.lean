module

/- Attributed higher-client port of ReferenceCauchyPencilTableRowLoopWork; original guarded
source SHA256 5fba1bceeea7dcc2095c9ba1f69e7a86c662b67d089f4406eb1a8aa1410e1a4d. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableRowsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableRowLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableInvariant
open NLAFFTClientReferenceCauchyPencilTableTransitions NLAFFTClientReferenceCauchyPencilTableRows

theorem row_loop (radix n k row lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 5)
    (h : Invariant radix n k lambda left right B (row*k) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=0) (hr : row≤k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex original.memory lambda i‖≤2) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 10 ∧
      Invariant radix n k lambda left right B (k*k) original t ∧
      t.indices 43602=k ∧ t.indices 43603=0 ∧
      ticks≤(k-row)*(k*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3)+5)+1 := by
  have loop : ∀ remaining row,k=row+remaining → ∀ state : MachineState,
      state.pc=address radix 5 →
      Invariant radix n k lambda left right B (row*k) original state →
      state.indices 43602=row → state.indices 43603=0 →
      ∃ ticks t,execute (tableProgram radix) ticks state=some t ∧ t.pc=address radix 10 ∧
        Invariant radix n k lambda left right B (k*k) original t ∧
        t.indices 43602=k ∧ t.indices 43603=0 ∧
        ticks≤remaining*(k*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3)+5)+1 := by
    intro remaining
    induction remaining with
    | zero =>
      intro row hk state hpc hs hrow hcol
      have heq : row=k := by omega
      have hrowK : state.indices 43602=k:=hrow.trans heq
      have hsK : Invariant radix n k lambda left right B (k*k) original state := by
        simpa only [heq] using hs
      exact ⟨1,{state with pc:=address radix 10},
        row_exit radix n k lambda left right B state hpc hs.cache hrowK,
        rfl,pc_transfer radix n k lambda left right B (k*k) (address radix 10) original state hsK,
        hrowK,hcol,by omega⟩
    | succ remaining ih =>
      intro row hk state hpc hs hrow hcol
      have hrowLt : row<k := by omega
      obtain ⟨tc,a,he,hpcA,ha,har,hac,htc⟩:=row_step radix n k row lambda left right B
        hRadix original state hpc hs hrow hcol hrowLt hLambda hLeft hRight hNorm
      obtain ⟨ts,b,hRun,hpcB,hb,hbr,hbc,hts⟩:=ih (row+1) (by omega) a hpcA ha har hac
      refine ⟨tc+ts,b,?_,hpcB,hb,hbr,hbc,?_⟩
      · rw [execute_add,he,Option.bind_some];exact hRun
      · nlinarith
  exact loop (k-row) row (by omega) s hp h hRow hCol

end NLAFFTClientReferenceCauchyPencilTableRowLoop
