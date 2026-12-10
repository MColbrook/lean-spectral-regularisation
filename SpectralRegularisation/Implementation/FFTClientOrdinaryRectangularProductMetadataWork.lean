module

/- Attributed higher-client port of OrdinaryRectangularProductMetadataWork; original guarded
source SHA256 5a9e8b302fddc5f9d478aaa37aecd62148b0542ea0c60e3a078759baea29fb16. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientOrdinaryRectangularProductProgram NLAFFTClientOrdinaryRectangularProductCalls
open NLAFFTClientOrdinaryRectangularProductData

theorem prepared_pc (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared b next xs s).pc=address next := rfl

theorem fixed_prepared (b next n k K L B : ℕ) (s : MachineState)
    (h : Fixed n k K L B s) (xs : List Assignment)
    (hx : xs=rowAssignments ∨ xs=dotAssignments ∨ xs=columnAssignments ∨
      xs=nextRowAssignments ∨ xs=returnAssignments) :
    Fixed n k K L B (prepared b next xs s) := by
  have hs : Fixed n k K L B {s with pc:=0} :=
    fixed_transfer n k K L B s _ h (fun _ _=>rfl)
  have hr:=fixed_after_settings n k K L B {s with pc:=0} hs xs (by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [rowAssignments,dotAssignments,columnAssignments,nextRowAssignments,
        returnAssignments,destination,fixedSlots])
  apply fixed_transfer n k K L B (run xs {s with pc:=0}) _ hr
  intro i _
  exact prepared_index b next xs s i

theorem setting_high (b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=headerAssignments ∨ xs=rowAssignments ∨ xs=dotAssignments ∨
      xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments)
    (r : ℕ) (hr : 47200≤r) : (prepared b next xs s).indices r=s.indices r := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<47200 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [headerAssignments,rowAssignments,dotAssignments,columnAssignments,
        nextRowAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem dot_argument_high (s : MachineState) (r : ℕ) (hr : 47000≤r) :
    (prepared 4 5 dotAssignments s).indices r=s.indices r := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈dotAssignments,destination a<47000 := by
    simp [dotAssignments,destination]
  have hda:=hd a ha
  omega

theorem header_ready (n k K L B : ℕ) (s : MachineState)
    (hk : s.indices 47000=k) (hn : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B) :
    RowReady n k K L B 0 (prepared 0 1 headerAssignments s) := by
  have h:=row_header n k K L B {s with pc:=0} hk hn hK hL hB
  refine ⟨?_,?_,?_,?_⟩
  · apply fixed_transfer n k K L B (run headerAssignments {s with pc:=0}) _ h.toFixed
    intro i _
    exact prepared_index 0 1 headerAssignments s i
  · simpa [prepared_index] using h.row_eq
  · simpa [prepared_index] using h.left_eq
  · simpa [prepared_index] using h.output_eq

theorem row_ready (n k K L B row : ℕ) (s : MachineState)
    (h : RowReady n k K L B row s) :
    ColumnReady n k K L B row 0 (prepared 2 3 rowAssignments s) := by
  refine ⟨fixed_prepared 2 3 n k K L B s h.toFixed _ (Or.inl rfl),?_,?_,?_,?_,?_⟩
  · simpa [prepared_index,rowAssignments,run,applyAssignment,value,destination] using h.row_eq
  · simp [prepared_index,rowAssignments,run,applyAssignment,value,destination]
  · simpa [prepared_index,rowAssignments,run,applyAssignment,value,destination] using h.left_eq
  · simp [prepared_index,rowAssignments,run,applyAssignment,value,destination,h.L_eq,h.zero_eq]
  · simpa [prepared_index,rowAssignments,run,applyAssignment,value,destination,Nat.mul_assoc] using h.output_eq

theorem dot_arguments (n k K L B row col : ℕ) (s : MachineState)
    (h : ColumnReady n k K L B row col s) :
    ColumnReady n k K L B row col (prepared 4 5 dotAssignments s) ∧
    (prepared 4 5 dotAssignments s).indices 0=k ∧
    (prepared 4 5 dotAssignments s).indices 1=n ∧
    (prepared 4 5 dotAssignments s).indices 15=K+2*row*k ∧
    (prepared 4 5 dotAssignments s).indices 16=L+2*col ∧
    (prepared 4 5 dotAssignments s).indices 17=B+2*(row*n+col) := by
  refine ⟨column_high_transfer n k K L B row col s _ h (dot_argument_high s),?_,?_,?_,?_,?_⟩ <;>
    simp [prepared_index,dotAssignments,run,applyAssignment,value,destination,
      h.k_eq,h.n_eq,h.zero_eq,h.left_eq,h.right_eq,h.output_eq]

theorem column_ready (n k K L B row col : ℕ) (s : MachineState)
    (h : ColumnReady n k K L B row col s) :
    ColumnReady n k K L B row (col+1) (prepared 6 3 columnAssignments s) := by
  refine ⟨fixed_prepared 6 3 n k K L B s h.toFixed _ (Or.inr (Or.inr (Or.inl rfl))),
    ?_,?_,?_,?_,?_⟩
  · simpa [prepared_index,columnAssignments,run,applyAssignment,value,destination] using h.row_eq
  · simp [prepared_index,columnAssignments,run,applyAssignment,value,destination,h.column_eq,h.one_eq]
  · simpa [prepared_index,columnAssignments,run,applyAssignment,value,destination] using h.left_eq
  · simp [prepared_index,columnAssignments,run,applyAssignment,value,destination,h.right_eq,h.two_eq]
    omega
  · simp [prepared_index,columnAssignments,run,applyAssignment,value,destination,h.output_eq,h.two_eq]
    omega

theorem next_row_ready (n k K L B row : ℕ) (s : MachineState)
    (h : ColumnReady n k K L B row n s) :
    RowReady n k K L B (row+1) (prepared 7 1 nextRowAssignments s) := by
  refine ⟨fixed_prepared 7 1 n k K L B s h.toFixed _
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_,?_,?_⟩
  · simp [prepared_index,nextRowAssignments,run,applyAssignment,value,destination,h.row_eq,h.one_eq]
  · simp [prepared_index,nextRowAssignments,run,applyAssignment,value,destination,h.left_eq,h.stride_eq]
    ring
  · simp [prepared_index,nextRowAssignments,run,applyAssignment,value,destination,h.output_eq]
    ring

end NLAFFTClientOrdinaryRectangularProductMetadata
