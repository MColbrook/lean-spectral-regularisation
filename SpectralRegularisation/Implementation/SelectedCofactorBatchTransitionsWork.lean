module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchTransitions
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorLayout
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMetadata

theorem ready_prepared (column : Bool) (k count table output node b next : ℕ)
    (xs : List Assignment) (s : MachineState) (h : Ready k count table output node s)
    (hx : xs=vectorAssignments ∨ xs=copyAssignments column) :
    Ready k count table output node (prepared column b next xs s) := by
  apply ready_high_transfer k count table output node s _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hd : ∀a∈xs,destination a<56000 := by
    rcases hx with rfl|rfl <;> simp [vectorAssignments,copyAssignments,destination]
  have hda:=hd a ha
  omega

theorem copy_arguments (column : Bool) (k count table output node : ℕ)
    (s : MachineState) (h : Ready k count table output node s)
    (hRight : s.indices 16=rightBase k (workBase count k output))
    (hLeft : s.indices 17=leftBase k (workBase count k output)) :
    let t:=prepared column 5 6 (copyAssignments column) s
    t.indices 0=1 ∧ t.indices 1=k ∧ t.indices 2=k ∧ t.indices 3=k ∧
      t.indices 15=selectedBase column k (workBase count k output) ∧
      t.indices 16=rowBase k output node := by
  cases column <;>
    simp [prepared_index,copyAssignments,run,applyAssignment,value,destination,
      selectedBase,hRight,hLeft,h.k_eq,h.row_eq,h.zero_eq,h.one_eq]

theorem advance_ready (column : Bool) (k count table output node : ℕ)
    (s : MachineState) (h : Ready k count table output node s) :
    Ready k count table output (node+1) (prepared column 7 2 advanceAssignments s) := by
  refine ⟨cached_prepared column k count table output 7 2 advanceAssignments s h.toCached
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_,?_,?_⟩ <;>
    simp [prepared_index,advanceAssignments,run,applyAssignment,value,destination,
      h.node_eq,h.matrix_eq,h.row_eq,h.one_eq,h.matrixWords_eq,h.vectorWords_eq,
      matrixBase,rowBase,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]

theorem return_arguments (column : Bool) (k count table output : ℕ)
    (s : MachineState) (h : Cached k count table output s) :
    let t:=prepared column 8 9 returnAssignments s
    t.indices 0=count ∧ t.indices 1=k ∧ t.indices 15=output ∧
      t.indices 16=workBase count k output ∧ t.indices 17=finalEnd count k output ∧
      t.indices 18=finalEnd count k output ∧ t.indices 19=workBase count k output := by
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.count_eq,h.k_eq,h.output_eq,h.work_eq,h.end_eq,h.zero_eq]

end NLASelectedCofactorBatchTransitions
