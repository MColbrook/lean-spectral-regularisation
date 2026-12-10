module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsHeaderWork

@[expose] public section

/-! Persistent computed header, current-reference data and RAM frame.
These are derived internal invariants of the fixed caller, not Main inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAIndividualAllocatedDirectionsProgram NLAIndividualPhysicalSigns

def StableIndex (i : ℕ) : Prop :=
  (110000 ≤ i ∧ i ≤ 110038) ∨ i=110900 ∨
    (110910 ≤ i ∧ i ≤ 110913) ∨ (110940 ≤ i ∧ i ≤ 110961)

def ProtectedReal (r : ℕ) : Prop := r=89 ∨ (113 ≤ r ∧ r≠190 ∧ r≠191)

def memoryEnd (initial : MachineState) : ℕ :=
  initial.indices 31+arenaLength (initial.indices 0)+2*(initial.indices 0*initial.indices 0)+12*initial.indices 0

structure Parameters (initial current : MachineState) : Prop where
  indices : ∀ i,StableIndex i → current.indices i=(headerState initial).indices i

structure Persistent (initial current : MachineState) : Prop where
  parameters : Parameters initial current
  high : ∀ i,90000 ≤ i → (i < 110000 ∨ 112000 ≤ i) → current.indices i=initial.indices i
  memory : ∀ a,a < initial.indices 31 ∨ memoryEnd initial ≤ a → current.memory a=initial.memory a
  reals : ∀ r,ProtectedReal r → current.registers r=initial.registers r

theorem stable_low (i : ℕ) (hi : StableIndex i) : 110000 ≤ i := by unfold StableIndex at hi;omega

theorem stable_not_compiler_scratch (i : ℕ) (hi : StableIndex i) : i≠110901 := by
  unfold StableIndex at hi
  omega

theorem protected_low (r : ℕ) (hr : ProtectedReal r) : 8 ≤ r := by unfold ProtectedReal at hr;omega

theorem Parameters.transfer {initial current final : MachineState} (h : Parameters initial current)
    (hf : ∀ i,StableIndex i → final.indices i=current.indices i) : Parameters initial final :=
  ⟨fun i hi=>(hf i hi).trans (h.indices i hi)⟩

theorem Parameters.pc_transfer {initial current : MachineState} (h : Parameters initial current) (pc : ℕ) :
    Parameters initial {current with pc:=pc} := ⟨h.indices⟩

theorem Persistent.transfer {initial current final : MachineState} (h : Persistent initial current)
    (hP : ∀ i,StableIndex i → final.indices i=current.indices i)
    (hI : ∀ i,90000 ≤ i → (i < 110000 ∨ 112000 ≤ i) → final.indices i=current.indices i)
    (hM : ∀ a,a < initial.indices 31 ∨ memoryEnd initial ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,ProtectedReal r → final.registers r=current.registers r) : Persistent initial final :=
  ⟨h.parameters.transfer hP,fun i hi ho=>(hI i hi ho).trans (h.high i hi ho),
    fun a ha=>(hM a ha).trans (h.memory a ha),fun r hr=>(hR r hr).trans (h.reals r hr)⟩

theorem Persistent.pc_transfer {initial current : MachineState} (h : Persistent initial current) (pc : ℕ) :
    Persistent initial {current with pc:=pc} := ⟨h.parameters.pc_transfer pc,h.high,h.memory,h.reals⟩

theorem Persistent.header (initial : MachineState) : Persistent initial (headerState initial) := by
  refine ⟨⟨fun _ _=>rfl⟩,?_,?_,?_⟩
  · intro i hi ho
    exact header_index_frame initial i (by rcases ho with h|h;exact Or.inl h;exact Or.inr (Or.inl h))
  · intro a ha
    exact congrFun (run_memory headerAssignments {initial with pc:=0}) a
  · intro r hr
    exact congrFun (run_reals headerAssignments {initial with pc:=0}) r

def SafeSetup (assignments : List Assignment) : Prop := assignments.all (fun a=>decide
  ((destination a < 90000 ∨ (110000 ≤ destination a ∧ destination a < 112000)) ∧
    ¬((110000 ≤ destination a ∧ destination a ≤ 110038) ∨ destination a=110900 ∨
      (110910 ≤ destination a ∧ destination a ≤ 110913) ∨
      (110940 ≤ destination a ∧ destination a ≤ 110961))))=true

theorem setup_copy_safe (sourceSlot outputSlot countSlot : ℕ) : SafeSetup (copySetup sourceSlot outputSlot countSlot) := by simp [SafeSetup,copySetup,destination]
theorem setup_transpose_safe (sourceSlot outputSlot : ℕ) : SafeSetup (transposeSetup sourceSlot outputSlot) := by simp [SafeSetup,transposeSetup,destination]
theorem setup_selector_safe : SafeSetup selectorSetup := by simp [SafeSetup,selectorSetup,destination]
theorem setup_pack_safe (sourceSlot outputSlot : ℕ) : SafeSetup (packSetup sourceSlot outputSlot) := by simp [SafeSetup,packSetup,destination]
theorem setup_product_safe (matrixSlot vectorSlot outputSlot : ℕ) :
    SafeSetup (productSetup matrixSlot vectorSlot outputSlot) := by simp [SafeSetup,productSetup,destination]
theorem setup_map_safe (sourceSlot : ℕ) : SafeSetup (mapSetup sourceSlot) := by simp [SafeSetup,mapSetup,destination]
theorem setup_restore_safe : SafeSetup restoreAssignments := by unfold SafeSetup;decide +kernel

theorem Persistent.run {initial current : MachineState} (h : Persistent initial current)
    (assignments : List Assignment) (hs : SafeSetup assignments) : Persistent initial (run assignments current) := by
  apply h.transfer
  · intro i hi
    apply run_index_outside
    intro a ha he
    have hh:=of_decide_eq_true ((List.all_eq_true.mp hs) a ha)
    exact hh.2 (he ▸ hi)
  · intro i hi ho
    apply run_index_outside
    intro a ha he
    have hh:=of_decide_eq_true ((List.all_eq_true.mp hs) a ha)
    rw [←he] at hh
    omega
  · intro a ha
    exact congrFun (run_memory assignments current) a
  · intro r hr
    exact congrFun (run_reals assignments current) r

theorem Persistent.output {initial current final : MachineState} (h : Persistent initial current)
    (output count : ℕ) (hL : initial.indices 31 ≤ output) (hU : output+count ≤ memoryEnd initial)
    (hP : ∀ i,StableIndex i → final.indices i=current.indices i)
    (hI : ∀ i,90000 ≤ i → (i < 110000 ∨ 112000 ≤ i) → final.indices i=current.indices i)
    (hM : ∀ a,a < output ∨ output+count ≤ a → final.memory a=current.memory a)
    (hR : ∀ r,ProtectedReal r → final.registers r=current.registers r) : Persistent initial final := by
  apply h.transfer hP hI ?_ hR
  intro a ha
  exact hM a (by rcases ha with ha|ha;exact Or.inl (by omega);exact Or.inr (by omega))

end NLAIndividualAllocatedDirectionsState
end
