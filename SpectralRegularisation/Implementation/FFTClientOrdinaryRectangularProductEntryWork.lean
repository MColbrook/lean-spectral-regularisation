module

/- Attributed higher-client port of OrdinaryRectangularProductEntryWork; original guarded
source SHA256 68c592442ba777589e2cdd51d76737c1c59a4f7b443f7c35df0395b5b454127b. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant
open NLAFFTClientOrdinaryRectangularProductProgram NLAFFTClientOrdinaryRectangularProductCalls
open NLAFFTClientOrdinaryRectangularProductData NLAFFTClientOrdinaryRectangularProductMetadata
open NLAOrdinaryRectangularProductWords NLAFFTClientOrdinaryRectangularProductInvariant

theorem entry_execute (initial s : MachineState) (n k K L B row col : ℕ)
    (hp : s.pc=address 4) (hc : ColumnReady n k K L B row col s)
    (ha : Accumulated initial n k K L B (row*n+col) s)
    (hr : row < k) (hcol : col < n)
    (hK : K+2*k*k≤B) (hL : L+2*k*n≤B) :
    ∃final, execute matrixProgram (18*k+19) s=some final ∧
      final.pc=address 6 ∧ ColumnReady n k K L B row col final ∧
      Accumulated initial n k K L B (row*n+col+1) final := by
  let args:=prepared 4 5 dotAssignments s
  have hargs:=dot_arguments n k K L B row col s hc
  have hexArgs : execute matrixProgram 6 s=some args := by
    exact setup_execution 4 5 dotAssignments (by decide) rfl s hp
  have hacc : Accumulated initial n k K L B (row*n+col) args :=
    accumulated_prepared initial n k K L B _ 4 5 s ha dotAssignments
      (Or.inr (Or.inr (Or.inl rfl)))
  let start : MachineState:={args with pc:=0}
  obtain ⟨result,he,hh,hpc,hw,hm,hi,hre⟩:=
    NLAOrdinaryComplexDotExecution.dotProgram_correct start rfl
  have h0 : start.indices 0=k:=hargs.2.1
  have h1 : start.indices 1=n:=hargs.2.2.1
  have h15 : start.indices 15=K+2*row*k:=hargs.2.2.2.1
  have h16 : start.indices 16=L+2*col:=hargs.2.2.2.2.1
  have h17 : start.indices 17=B+2*(row*n+col):=hargs.2.2.2.2.2
  have hCall : execute matrixProgram (18*k+13) args=
      some (callResult 5 6 result) := by
    have h:=execute_call 5 6 dotProgram (by decide) rfl args result
      (prepared_pc 4 5 dotAssignments s) (18*k+12) (by simpa [h0] using he) hh
    simpa only [Nat.add_assoc] using h
  have hPrefix : ∀x, x < B → start.memory x=initial.memory x := by
    intro x hx
    exact hacc.memory_frame x (Or.inl hx)
  have hValue : prefixValue start k=entryValue initial.memory n k K L row col :=
    prefix_entry initial.memory n k K L B row col start hr hcol hK hL
      h0 h1 h15 h16 hPrefix
  let final:=callResult 5 6 result
  have hFinalWord : readComplex final.memory (B+2*(row*n+col)) 0=
      entryValue initial.memory n k K L row col := by
    change readComplex result.memory (B+2*(row*n+col)) 0=_
    rw [h0,h17] at hw
    exact hw.trans hValue
  have hFinalMemory : ∀x, x < B+2*(row*n+col) ∨ B+2*(row*n+col)+2≤x →
      final.memory x=args.memory x := by
    intro x hx
    exact hm x (by simpa only [h17] using hx)
  have hFinalIndices : ∀r,47200≤r → final.indices r=args.indices r := by
    intro r hri
    exact hi r (by omega)
  have hFinalReals : ∀r,8≤r → final.registers r=args.registers r := by
    intro r hri;exact hre r hri
  refine ⟨final,?_,rfl,?_,?_⟩
  · rw [show 18*k+19=6+(18*k+13) by omega,execute_add,hexArgs,Option.bind_some]
    exact hCall
  · apply column_high_transfer n k K L B row col args final hargs.1
    intro r hri
    exact hi r (by omega)
  · exact accumulated_store initial n k K L B row col args final hacc hr hcol
      hFinalWord hFinalMemory hFinalIndices hFinalReals

end NLAFFTClientOrdinaryRectangularProductEntry
