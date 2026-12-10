module

/- Attributed higher-client port of ReferenceCauchyPencilTableMetadataWork; original guarded
source SHA256 c6fbf8473f45735a7e1ca663d09c12a1b94576e68d21eec695956043a9f66d7a. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableCalls NLAFFTClientReferenceCauchyPencilTableData

theorem cached_high_transfer (n k lambda left right B : ℕ) (s t : MachineState)
    (h : Cached n k lambda left right B s) (hi : ∀ i,43600 ≤ i → t.indices i=s.indices i) :
    Cached n k lambda left right B t := by
  apply cached_transfer n k lambda left right B s t h
  intro i hmem
  exact hi i (by simp [slots] at hmem;omega)

theorem cached_prepared (radix b next n k lambda left right B : ℕ)
    (s : MachineState) (h : Cached n k lambda left right B s) (xs : List Assignment)
    (hx : xs=denominatorAssignments ∨ xs=copyAssignments ∨ xs=rowAssignments ∨ xs=returnAssignments) :
    Cached n k lambda left right B (prepared radix b next xs s) := by
  have hs : Cached n k lambda left right B {s with pc:=0} :=
    cached_transfer n k lambda left right B s _ h (fun _ _=>rfl)
  have hr : Cached n k lambda left right B (run xs {s with pc:=0}) := by
    apply cached_after_settings n k lambda left right B _ hs xs
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [denominatorAssignments,copyAssignments,rowAssignments,returnAssignments,destination,slots]
  apply cached_transfer n k lambda left right B (run xs {s with pc:=0}) _ hr
  intro i _
  exact prepared_index radix b next xs s i

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=headerAssignments ∨ xs=denominatorAssignments ∨ xs=copyAssignments ∨ xs=rowAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 43900 ≤ i) : (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀ a∈xs,destination a<43900 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [headerAssignments,NLAFFTClientReferenceCauchyPencilScalarEntry.setupAssignments,
        denominatorAssignments,copyAssignments,rowAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem argument_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=denominatorAssignments ∨ xs=copyAssignments)
    (i : ℕ) (hi : 43600 ≤ i) : (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀ a∈xs,destination a<43600 := by
    rcases hx with rfl|rfl <;> simp [denominatorAssignments,copyAssignments,destination]
  have hda:=hd a ha
  omega

theorem header_counters (s : MachineState) :
    (run headerAssignments s).indices 43602=0 ∧ (run headerAssignments s).indices 43603=0 := by
  simp [headerAssignments,NLAFFTClientReferenceCauchyPencilScalarEntry.setupAssignments,run,applyAssignment,destination,value]

theorem rowCopy_frontier (ticks : ℕ) (s t : MachineState)
    (he : execute NLAStridedRowCopyProgram.rowCopyProgram ticks s=some t) : t.indices 17=s.indices 17 := by
  apply execute_keeps_index NLAStridedRowCopyProgram.rowCopyProgram 17 ticks s t _ he
  unfold programKeepsIndex
  decide

theorem denominator_length : denominatorAssignments.length=5 := by rfl
theorem copy_length : copyAssignments.length=6 := by rfl

end NLAFFTClientReferenceCauchyPencilTableMetadata
