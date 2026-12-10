module

/- Attributed higher-client port of ReferenceCauchyPencilTableTransitionsWork; original
guarded source SHA256 5aa5a8b957423783c8e4fc94fe96828232258deedb071c0d5530650ee37c94f4.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableTransitions
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableCalls
open NLAFFTClientReferenceCauchyPencilTableData NLAFFTClientReferenceCauchyPencilTableMetadata
open NLAFFTClientReferenceCauchyPencilTableControl

theorem cached_pc (n k lambda left right B pc : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) : Cached n k lambda left right B {s with pc:=pc} := by
  apply cached_transfer n k lambda left right B s _ h
  intro i _;rfl

theorem row_enter (radix n k lambda left right B row : ℕ) (s : MachineState)
    (hp : s.pc=address radix 5) (h : Cached n k lambda left right B s)
    (hRow : s.indices 43602=row) (hr : row<k) :
    execute (tableProgram radix) 1 s=some {s with pc:=address radix 6} := by
  simp [execute,step,hp,row_instruction,hRow,h.kArg,hr]

theorem row_exit (radix n k lambda left right B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 5) (h : Cached n k lambda left right B s)
    (hRow : s.indices 43602=k) :
    execute (tableProgram radix) 1 s=some {s with pc:=address radix 10} := by
  simp [execute,step,hp,row_instruction,hRow,h.kArg]

theorem column_enter (radix n k lambda left right B column : ℕ) (s : MachineState)
    (hp : s.pc=address radix 6) (h : Cached n k lambda left right B s)
    (hCol : s.indices 43603=column) (hc : column<k) :
    execute (tableProgram radix) 1 s=some {s with pc:=address radix 7} := by
  simp [execute,step,hp,column_instruction,hCol,h.kArg,hc]

theorem column_exit (radix n k lambda left right B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 6) (h : Cached n k lambda left right B s)
    (hCol : s.indices 43603=k) :
    execute (tableProgram radix) 1 s=some {s with pc:=address radix 9} := by
  simp [execute,step,hp,column_instruction,hCol,h.kArg]

theorem bump_execute (radix : ℕ) (s : MachineState) (hp : s.pc=address radix 8) :
    execute (tableProgram radix) 1 s=some (countedLoopBump s 43603 43800 (address radix 6)) := by
  simp [execute,step,hp,bump_instruction,countedLoopBump]

theorem bump_cached (radix n k lambda left right B : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) :
    Cached n k lambda left right B (countedLoopBump s 43603 43800 (address radix 6)) := by
  apply cached_transfer n k lambda left right B s _ h
  intro i hi
  have hn : i≠43603 := by
    intro he
    subst i
    norm_num [slots] at hi
  simp [countedLoopBump,hn]

theorem bump_column (radix n k lambda left right B column : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) (hc : s.indices 43603=column) :
    (countedLoopBump s 43603 43800 (address radix 6)).indices 43603=column+1 := by
  simp [countedLoopBump,hc,h.loopOne]

theorem bump_other (radix : ℕ) (s : MachineState) (i : ℕ) (hi : i≠43603) :
    (countedLoopBump s 43603 43800 (address radix 6)).indices i=s.indices i := by
  simp [countedLoopBump,hi]

theorem row_advance (radix n k lambda left right B row : ℕ) (s : MachineState)
    (hp : s.pc=address radix 9) (h : Cached n k lambda left right B s)
    (hr : s.indices 43602=row) :
    ∃ t,execute (tableProgram radix) 3 s=some t ∧ t.pc=address radix 5 ∧
      Cached n k lambda left right B t ∧ t.indices 43602=row+1 ∧ t.indices 43603=0 ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,43900 ≤ i → t.indices i=s.indices i) ∧ t.indices 17=s.indices 17 := by
  let t:=prepared radix 9 5 rowAssignments s
  have hc:=cached_prepared radix 9 5 n k lambda left right B s h rowAssignments (Or.inr (Or.inr (Or.inl rfl)))
  have hh:=row_values n k lambda left right B row {s with pc:=0} (cached_pc n k lambda left right B 0 s h) hr
  refine ⟨t,?_,rfl,hc,?_,?_,prepared_memory radix 9 5 rowAssignments s,
    prepared_reals radix 9 5 rowAssignments s,?_,?_⟩
  · exact setup_execution radix 9 5 rowAssignments (by decide) rfl s hp
  · rw [prepared_index];exact hh.1
  · rw [prepared_index];exact hh.2
  · exact setting_high radix 9 5 rowAssignments s (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact prepared_high radix 9 5 rowAssignments s 17 (by simp [rowAssignments,destination])

end NLAFFTClientReferenceCauchyPencilTableTransitions
