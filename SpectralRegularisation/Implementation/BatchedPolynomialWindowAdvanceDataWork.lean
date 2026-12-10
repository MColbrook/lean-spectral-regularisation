module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowStateWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowAdvanceData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowState

def afterAssignments (wrapped : Bool) : List Assignment :=
  advanceAssignments++(if wrapped then wrapAssignments else [])

def afterState (wrapped : Bool) (s : MachineState) : MachineState :=
  countedLoopBump (run (afterAssignments wrapped) s) 12711 12720 (address 1)

theorem run_indices_congr (args : List Assignment) (s t : MachineState)
    (h : s.indices=t.indices) : (run args s).indices=(run args t).indices := by
  induction args generalizing s t with
  | nil => exact h
  | cons a tail ih =>
    apply ih (applyAssignment a s) (applyAssignment a t)
    simp only [applyAssignment,h]

theorem run_append (first second : List Assignment) (s : MachineState) :
    run (first++second) s=run second (run first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons a tail ih => exact ih (applyAssignment a s)

theorem after_cached (wrapped : Bool) (L : Layout) (done row col : ℕ) (s : MachineState)
    (hc : Cached L done row col s) :
    Cached L (done+1) (if wrapped then row+1 else row) (if wrapped then 0 else col+1)
      (afterState wrapped s) := by
  have hKeeps : ∀ a∈afterAssignments wrapped, ¬paramSlot (destination a) := by
    cases wrapped <;> simp [afterAssignments,advanceAssignments,wrapAssignments,destination,paramSlot]
  have hp : Params L (afterState wrapped s) := by
    apply params_transfer L s _ hc.params
    intro i hi
    have hne : i≠12711 := by dsimp only [paramSlot] at hi;omega
    change (Function.update (run (afterAssignments wrapped) s).indices 12711 _) i=s.indices i
    rw [Function.update_of_ne hne]
    apply run_index_outside
    intro a ha heq
    apply hKeeps a ha
    simpa only [←heq] using hi
  refine ⟨hp,?_⟩
  constructor <;> cases wrapped <;>
    simp [afterState,afterAssignments,advanceAssignments,wrapAssignments,run,
      countedLoopBump,applyAssignment,destination,value,
      hc.params.one,hc.params.zero,hc.params.colStart,hc.params.rowStep,
      hc.params.colStep,hc.params.outputWords,
      hc.pointers.counter,hc.pointers.rowCounter,hc.pointers.colCounter,
      hc.pointers.absoluteRow,hc.pointers.absoluteCol,hc.pointers.rowBase,
      hc.pointers.sourceCursor,hc.pointers.outputCursor,
      rowBase,sourceCursor,outputCursor,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLABatchedPolynomialWindowAdvanceData
