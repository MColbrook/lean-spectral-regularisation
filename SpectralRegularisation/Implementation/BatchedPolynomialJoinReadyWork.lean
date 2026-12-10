module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinDataWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinReady
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData

theorem pointers_transfer (L : Layout) (row col : ℕ) (s t : MachineState)
    (hp : Pointers L row col s) (hi : ∀ i, 16500 ≤ i → t.indices i=s.indices i) :
    Pointers L row col t := by
  exact ⟨(hi 16600 (by omega)).trans hp.row_eq,(hi 16601 (by omega)).trans hp.col_eq,
    (hi 16602 (by omega)).trans hp.offset_eq,(hi 16603 (by omega)).trans hp.source_eq,
    (hi 16604 (by omega)).trans hp.destination_eq,(hi 16522 (by omega)).trans hp.count_eq⟩

theorem row_ready (L : Layout) (row : ℕ) (s : MachineState) (hc : Params L s)
    (hp : OuterPointers L row s) : Pointers L row 0 (run rowAssignments s) := by
  constructor <;> simp [rowAssignments,run,applyAssignment,destination,value,
    hc.inputCount_eq,hc.outputCount_eq,hc.output_eq,hc.two_eq,
    hp.row_eq,hp.offset_eq,hp.source_eq,count_by_subtraction,destinationPointer]

theorem add_ready (L : Layout) (row col : ℕ) (s : MachineState) (hc : Params L s)
    (hp : Pointers L row col s) :
    (run addAssignments s).indices 0=addCount L row ∧
      (run addAssignments s).indices 16=sourcePointer L row col ∧
      (run addAssignments s).indices 17=destinationPointer L row col := by
  simp [addAssignments,run,applyAssignment,destination,value,hc.zero_eq,
    hp.count_eq,hp.source_eq,hp.destination_eq]

theorem add_pointers (L : Layout) (row col : ℕ) (s : MachineState)
    (hp : Pointers L row col s) : Pointers L row col (run addAssignments s) := by
  apply pointers_transfer L row col s _ hp
  intro i hi
  apply run_index_outside
  intro a ha
  have hWrites : ∀ a∈addAssignments, destination a<16500 := by simp [addAssignments,destination]
  have hLow:=hWrites a ha
  omega

theorem pointer_advanced (L : Layout) (row col : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L row col s) :
    Pointers L row (col+1)
      (countedLoopBump (run pointerAssignments s) 16601 16509 (address 4)) := by
  constructor <;> simp [countedLoopBump,pointerAssignments,run,applyAssignment,destination,value,
    hp.row_eq,hp.col_eq,hp.offset_eq,hp.source_eq,hp.destination_eq,hp.count_eq,
    hc.one_eq,hc.sourceStride_eq,hc.outputStride_eq,sourcePointer,destinationPointer] <;> ring

theorem outer_advanced (L : Layout) (row : ℕ) (s : MachineState)
    (hc : Params L s) (hp : Pointers L row L.cols s) :
    OuterPointers L (row+1)
      (countedLoopBump (run shiftAssignments s) 16600 16509 (address 2)) := by
  constructor
  · simp [countedLoopBump,shiftAssignments,run,applyAssignment,destination,value,hp.row_eq,hc.one_eq]
  · simp [countedLoopBump,shiftAssignments,run,applyAssignment,destination,value,
      hp.offset_eq,hc.step_eq,offset] <;> ring
  · change s.indices 16603=sourcePointer L (row+1) 0
    rw [hp.source_eq]
    dsimp only [sourcePointer]
    ring

theorem return_ready (L : Layout) (s : MachineState) (hc : Params L s) :
    (run returnAssignments s).indices 0=L.cols ∧ (run returnAssignments s).indices 1=L.outputCount ∧
      (run returnAssignments s).indices 15=L.output ∧ (run returnAssignments s).indices 16=outputEnd L := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.cols_eq,hc.outputCount_eq,hc.output_eq,hc.outputEnd_eq,hc.zero_eq]

end NLABatchedPolynomialJoinReady

