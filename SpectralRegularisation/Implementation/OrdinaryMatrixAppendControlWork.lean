module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAOrdinaryMatrixAppendProgram NLAOrdinaryMatrixAppendInvariant

theorem setup_cached (rows count source tail output : ℕ) (s : MachineState)
    (hr : s.indices 49600=rows) (hc : s.indices 49601=count)
    (hs : s.indices 49602=source) (ht : s.indices 49603=tail)
    (ho : s.indices 49604=output) :
    Cached rows count source tail output 0 (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,value,destination,
      hr,hc,hs,ht,ho,Nat.mul_comm]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=rowAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 49800≤ i) :
    (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀a∈xs,destination a<49800 := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,rowAssignments,advanceAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem row_cached (rows count source tail output row : ℕ) (s : MachineState)
    (h : Cached rows count source tail output row s) :
    Cached rows count source tail output row (run rowAssignments s) := by
  apply cached_transfer rows count source tail output row s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀a∈rowAssignments,destination a<49700 := by simp [rowAssignments,destination]
  have hda:=hd a ha
  omega

theorem row_ready (rows count source tail output row : ℕ) (s : MachineState)
    (h : Cached rows count source tail output row s) :
    let t:=run rowAssignments s
    t.indices 49500=count ∧ t.indices 49501=source+row*(2*count) ∧
      t.indices 49502=tail+2*row ∧ t.indices 49503=output+row*(2*(count+1)) := by
  dsimp only
  simp [rowAssignments,run,applyAssignment,value,destination,h.rows_eq,h.count_eq,h.source_eq,h.tail_eq,h.output_eq,h.counter_eq,h.source_cursor,h.tail_cursor,h.output_cursor,h.source_stride,h.output_stride,h.capacity,h.zero_eq,h.one_eq,h.two_eq]

theorem return_ready (rows count source tail output row : ℕ) (s : MachineState)
    (h : Cached rows count source tail output row s) :
    let t:=run returnAssignments s
    t.indices 0=rows ∧ t.indices 1=count+1 ∧ t.indices 15=output ∧
      t.indices 16=output+row*(2*(count+1)) ∧
      t.indices 17=output+row*(2*(count+1)) := by
  dsimp only
  simp [returnAssignments,run,applyAssignment,value,destination,h.rows_eq,h.count_eq,h.source_eq,h.tail_eq,h.output_eq,h.counter_eq,h.source_cursor,h.tail_cursor,h.output_cursor,h.source_stride,h.output_stride,h.capacity,h.zero_eq,h.one_eq,h.two_eq]

theorem advance_cached (rows count source tail output row : ℕ) (s : MachineState)
    (h : Cached rows count source tail output row s) :
    Cached rows count source tail output (row+1)
      (countedLoopBump (run advanceAssignments s) 49705 49791 (address 1)) := by
  constructor <;>
    simp [countedLoopBump,advanceAssignments,run,applyAssignment,value,destination,
      h.rows_eq,h.count_eq,h.source_eq,h.tail_eq,h.output_eq,h.counter_eq,h.source_cursor,h.tail_cursor,h.output_cursor,h.source_stride,h.output_stride,h.capacity,h.zero_eq,h.one_eq,h.two_eq,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.mul_comm] <;> ring

end NLAOrdinaryMatrixAppendControl
