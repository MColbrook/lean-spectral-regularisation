module

/- Attributed higher-client port of BatchIdentityMinusMetadataWork; original guarded source
SHA256 ef721c1af5b9a4a6fa111078d36d63b98ac8c7b9205daab119330cbc68c7c924. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData

theorem prepared_pc (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared b next xs s).pc=address next := rfl

theorem cached_prepared (b next N k T A : ℕ) (s : MachineState)
    (h : Cached N k T A s) (xs : List Assignment)
    (hx : xs=rowAssignments ∨ xs=gatherAssignments ∨ xs=writerAssignments ∨
      xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments) :
    Cached N k T A (prepared b next xs s) := by
  have hs : Cached N k T A {s with pc:=0} :=
    cached_transfer N k T A s _ h (fun _ _=>rfl)
  have hr:=cached_after_settings N k T A {s with pc:=0} hs xs (by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [rowAssignments,gatherAssignments,writerAssignments,columnAssignments,
        nextRowAssignments,returnAssignments,destination,slots])
  apply cached_transfer N k T A (run xs {s with pc:=0}) _ hr
  intro i _
  exact prepared_index b next xs s i

theorem setting_high (b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=headerAssignments ∨ xs=rowAssignments ∨ xs=gatherAssignments ∨
      xs=writerAssignments ∨ xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments)
    (r : ℕ) (hr : 47900≤r) : (prepared b next xs s).indices r=s.indices r := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 47900 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [headerAssignments,rowAssignments,gatherAssignments,writerAssignments,
        columnAssignments,nextRowAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem header_ready (N k T A : ℕ) (s : MachineState)
    (hN : s.indices 47800=N) (hk : s.indices 47801=k)
    (hT : s.indices 47802=T) (hA : s.indices 47803=A) :
    RowReady N k T A 0 (prepared 0 1 headerAssignments s) := by
  have h:=header_row N k T A {s with pc:=0} hN hk hT hA
  refine ⟨?_,?_⟩
  · apply cached_transfer N k T A (run headerAssignments {s with pc:=0}) _ h.toCached
    intro i _
    exact prepared_index 0 1 headerAssignments s i
  · simpa [prepared_index] using h.row_eq

theorem row_ready (N k T A row : ℕ) (s : MachineState) (h : RowReady N k T A row s) :
    ColumnReady N k T A row 0 (prepared 2 3 rowAssignments s) := by
  refine ⟨cached_prepared 2 3 N k T A s h.toCached _ (Or.inl rfl),?_,?_⟩
  · simpa [prepared_index,rowAssignments,run,applyAssignment,value,destination] using h.row_eq
  · simp [prepared_index,rowAssignments,run,applyAssignment,value,destination]

theorem column_setup_unchanged (b next N k T A row col : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row col s) (xs : List Assignment)
    (hx : xs=gatherAssignments ∨ xs=writerAssignments ∨ xs=returnAssignments) :
    ColumnReady N k T A row col (prepared b next xs s) := by
  have hh : xs=rowAssignments ∨ xs=gatherAssignments ∨ xs=writerAssignments ∨
      xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments := by
    rcases hx with rfl|rfl|rfl <;> simp
  refine ⟨cached_prepared b next N k T A s h.toCached xs hh,?_,?_⟩
  · rcases hx with rfl|rfl|rfl <;>
      simpa [prepared_index,gatherAssignments,writerAssignments,returnAssignments,
        run,applyAssignment,value,destination] using h.row_eq
  · rcases hx with rfl|rfl|rfl <;>
      simpa [prepared_index,gatherAssignments,writerAssignments,returnAssignments,
        run,applyAssignment,value,destination] using h.column_eq

theorem gather_arguments (N k T A row col : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row col s) :
    let t:=prepared 4 5 gatherAssignments s
    ColumnReady N k T A row col t ∧
    t.indices 0=N ∧ t.indices 1=1 ∧ t.indices 2=k*k ∧ t.indices 3=1 ∧
    t.indices 15=T+2*(row*k+col) ∧ t.indices 16=A := by
  dsimp only
  refine ⟨column_setup_unchanged 4 5 N k T A row col s h _ (Or.inl rfl),?_⟩
  simp [prepared_index,gatherAssignments,run,applyAssignment,value,destination,
    h.count_eq,h.size_eq,h.table_eq,h.scratch_eq,h.stride_eq,h.row_eq,h.column_eq,
    h.one_eq,h.zero_eq,h.two_eq,Nat.mul_comm]

theorem writer_arguments (N k T A row col : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row col s) :
    let t:=prepared 6 7 writerAssignments s
    ColumnReady N k T A row col t ∧
    t.indices 43000=N ∧ t.indices 43001=k ∧ t.indices 43002=row ∧
    t.indices 43003=col ∧ t.indices 43004=A ∧ t.indices 43005=T := by
  dsimp only
  refine ⟨column_setup_unchanged 6 7 N k T A row col s h _
    (Or.inr (Or.inl rfl)),?_⟩
  simp [prepared_index,writerAssignments,run,applyAssignment,value,destination,
    h.count_eq,h.size_eq,h.table_eq,h.scratch_eq,h.row_eq,h.column_eq,h.zero_eq]

theorem column_ready (N k T A row col : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row col s) :
    ColumnReady N k T A row (col+1) (prepared 8 3 columnAssignments s) := by
  refine ⟨cached_prepared 8 3 N k T A s h.toCached _
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_,?_⟩
  · simpa [prepared_index,columnAssignments,run,applyAssignment,value,destination] using h.row_eq
  · simp [prepared_index,columnAssignments,run,applyAssignment,value,destination,
      h.column_eq,h.one_eq]

theorem next_row_ready (N k T A row : ℕ) (s : MachineState)
    (h : ColumnReady N k T A row k s) :
    RowReady N k T A (row+1) (prepared 9 1 nextRowAssignments s) := by
  refine ⟨cached_prepared 9 1 N k T A s h.toCached _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),?_⟩
  simp [prepared_index,nextRowAssignments,run,applyAssignment,value,destination,h.row_eq,h.one_eq]

end NLAFFTClientBatchIdentityMinusMetadata
