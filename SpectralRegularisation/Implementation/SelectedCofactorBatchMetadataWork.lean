module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData

theorem layout_ready (column : Bool) (k count table output : ℕ) (s : MachineState)
    (hk : s.indices 56000=k) (hc : s.indices 56001=count)
    (ht : s.indices 56002=table) (ho : s.indices 56003=output) :
    Cached k count table output (prepared column 0 1 layoutAssignments s) := by
  constructor <;>
    simp [prepared_index,layoutAssignments,run,applyAssignment,value,destination,
      hk,hc,ht,ho,workBase,finalEnd,vectorEnd_size,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem settings_low (column : Bool) (xs : List Assignment)
    (hx : xs=initialAssignments ∨ xs=vectorAssignments ∨ xs=copyAssignments column ∨
      xs=advanceAssignments ∨ xs=returnAssignments) :
    ∀a∈xs,destination a<56100 := by
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    simp [initialAssignments,vectorAssignments,copyAssignments,advanceAssignments,
      returnAssignments,destination]

theorem setting_high (column : Bool) (b next : ℕ) (xs : List Assignment)
    (s : MachineState)
    (hx : xs=layoutAssignments ∨ xs=initialAssignments ∨ xs=vectorAssignments ∨
      xs=copyAssignments column ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 56100 ≤ i) :
    (prepared column b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<56100 := by
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [layoutAssignments,initialAssignments,vectorAssignments,copyAssignments,
        advanceAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem cached_prepared (column : Bool) (k count table output b next : ℕ)
    (xs : List Assignment) (s : MachineState) (h : Cached k count table output s)
    (hx : xs=initialAssignments ∨ xs=vectorAssignments ∨ xs=copyAssignments column ∨
      xs=advanceAssignments ∨ xs=returnAssignments) :
    Cached k count table output (prepared column b next xs s) := by
  apply cached_transfer k count table output s _ h
  intro i hi
  apply prepared_high
  intro a ha he
  have hout : ∀a∈xs,destination a∉cachedSlots := by
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [initialAssignments,vectorAssignments,copyAssignments,advanceAssignments,
        returnAssignments,destination,cachedSlots]
  exact hout a ha (he ▸ hi)

theorem initial_ready (column : Bool) (k count table output : ℕ)
    (s : MachineState) (h : Cached k count table output s) :
    Ready k count table output 0 (prepared column 1 2 initialAssignments s) := by
  refine ⟨cached_prepared column k count table output 1 2 initialAssignments s h
    (Or.inl rfl),?_,?_,?_⟩ <;>
    simp [prepared_index,initialAssignments,run,applyAssignment,value,destination,
      h.table_eq,h.output_eq,h.zero_eq,matrixBase,rowBase]

theorem vector_arguments (column : Bool) (k count table output node : ℕ)
    (s : MachineState) (h : Ready k count table output node s) :
    let t:=prepared column 3 4 vectorAssignments s
    t.indices 0=k ∧ t.indices 15=matrixBase k table node ∧
      t.indices 16=workBase count k output := by
  simp [prepared_index,vectorAssignments,run,applyAssignment,value,destination,
    h.k_eq,h.matrix_eq,h.work_eq,h.zero_eq]

theorem prepared_pc (column : Bool) (b next : ℕ) (xs : List Assignment)
    (s : MachineState) : (prepared column b next xs s).pc=address column next := rfl

end NLASelectedCofactorBatchMetadata
