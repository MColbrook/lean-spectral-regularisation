module

/- Attributed higher-client port of BatchIdentityMinusControlWork; original guarded source
SHA256 3445e1e81076b5e13b47292381c4b42038875edde1fdaf43535600c857a9e2fa. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusControl
open DeterministicSpectralRegularisation
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusData NLAFFTClientBatchIdentityMinusInvariant

theorem row_fetch : batchProgram[address 1]?=
    some (.indexBranchLT 47804 47801 (address 2) (address 10)) := rfl
theorem column_fetch : batchProgram[address 3]?=
    some (.indexBranchLT 47805 47801 (address 4) (address 9)) := rfl

theorem row_guard (s : MachineState) (hp : s.pc=address 1) :
    execute batchProgram 1 s=some
      {s with pc:=if s.indices 47804 < s.indices 47801 then address 2 else address 10} := by
  by_cases h : s.indices 47804 < s.indices 47801 <;>
    simp [execute,step,hp,row_fetch,h]

theorem column_guard (s : MachineState) (hp : s.pc=address 3) :
    execute batchProgram 1 s=some
      {s with pc:=if s.indices 47805 < s.indices 47801 then address 4 else address 9} := by
  by_cases h : s.indices 47805 < s.indices 47801 <;>
    simp [execute,step,hp,column_fetch,h]

theorem row_at_pc (N k T A row p : ℕ) (s : MachineState) (h : RowReady N k T A row s) :
    RowReady N k T A row {s with pc:=p} :=
  row_high_transfer N k T A row s _ h (fun _ _=>rfl)

theorem column_at_pc (N k T A row col p : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row col s) : ColumnReady N k T A row col {s with pc:=p} :=
  column_high_transfer N k T A row col s _ h (fun _ _=>rfl)

theorem invariant_at_pc (initial : MachineState) (N k T A rank p : ℕ)
    (s : MachineState) (h : Invariant initial N k T A rank s) :
    Invariant initial N k T A rank {s with pc:=p} :=
  invariant_transfer initial N k T A rank s _ h rfl (fun _ _=>rfl) (fun _ _=>rfl)

end NLAFFTClientBatchIdentityMinusControl
