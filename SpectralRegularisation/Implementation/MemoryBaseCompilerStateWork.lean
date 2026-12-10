module

public import SpectralRegularisation

@[expose] public section

/-! Exact logical/physical memory relation for a fresh translated arena.
The source Nat addresses remain logical; the two compiler cells are the
only Nat coordinates ignored by the simulation relation. -/
noncomputable section
set_option autoImplicit false
namespace NLAMemoryBaseCompiler
open DeterministicSpectralRegularisation

structure StateRel (base scratch B : ℕ) (logical physical : MachineState) : Prop where
  pc : physical.pc=2*logical.pc
  registers : physical.registers=logical.registers
  indices : ∀ i,i≠base → i≠scratch → physical.indices i=logical.indices i
  base_value : physical.indices base=B
  memory : ∀ address,physical.memory (B+address)=logical.memory address

structure CoreRel (base scratch B : ℕ) (logical physical : MachineState) : Prop where
  registers : physical.registers=logical.registers
  indices : ∀ i,i≠base → i≠scratch → physical.indices i=logical.indices i
  base_value : physical.indices base=B
  memory : ∀ address,physical.memory (B+address)=logical.memory address

def logicalView (B : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=0,memory:=fun address=>s.memory (B+address)}

theorem initial_relation (base scratch B : ℕ) (s : MachineState)
    (hp : s.pc=0) (hBase : s.indices base=B) :
    StateRel base scratch B (logicalView B s) s := by
  exact ⟨by simpa only [logicalView,Nat.mul_zero] using hp,rfl,fun _ _ _=>rfl,hBase,fun _=>rfl⟩

theorem StateRel.core {base scratch B : ℕ} {logical physical : MachineState}
    (h : StateRel base scratch B logical physical) : CoreRel base scratch B logical physical :=
  ⟨h.registers,h.indices,h.base_value,h.memory⟩

theorem CoreRel.toState {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (hp : physical.pc=2*logical.pc) :
    StateRel base scratch B logical physical := ⟨hp,h.registers,h.indices,h.base_value,h.memory⟩

theorem CoreRel.pc_change {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (logicalPC physicalPC : ℕ) :
    CoreRel base scratch B {logical with pc:=logicalPC} {physical with pc:=physicalPC} :=
  ⟨h.registers,h.indices,h.base_value,h.memory⟩

theorem CoreRel.scratch_update {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (hne : base≠scratch) (value pc : ℕ) :
    CoreRel base scratch B logical
      {physical with pc:=pc,indices:=Function.update physical.indices scratch value} := by
  constructor
  · exact h.registers
  · intro i hi hj
    simpa only [Function.update_of_ne hj] using h.indices i hi hj
  · simpa only [Function.update_of_ne hne] using h.base_value
  · exact h.memory

theorem CoreRel.real_update {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (dst next : ℕ) (value : ℝ) :
    CoreRel base scratch B
      {logical with pc:=next,registers:=Function.update logical.registers dst value}
      {physical with pc:=2*next,registers:=Function.update physical.registers dst value} := by
  exact ⟨by rw [h.registers],h.indices,h.base_value,h.memory⟩

theorem CoreRel.index_update {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (dst next value : ℕ)
    (hBase : dst≠base) (hScratch : dst≠scratch) :
    CoreRel base scratch B
      {logical with pc:=next,indices:=Function.update logical.indices dst value}
      {physical with pc:=2*next,indices:=Function.update physical.indices dst value} := by
  constructor
  · exact h.registers
  · intro i hi hj
    by_cases hd : i=dst
    · subst i;simp
    · simpa only [Function.update_of_ne hd] using h.indices i hi hj
  · simpa only [Function.update_of_ne hBase.symm] using h.base_value
  · exact h.memory

theorem CoreRel.memory_update {base scratch B : ℕ} {logical physical : MachineState}
    (h : CoreRel base scratch B logical physical) (address next : ℕ) (value : ℝ) :
    CoreRel base scratch B
      {logical with pc:=next,memory:=Function.update logical.memory address value}
      {physical with pc:=2*next,memory:=Function.update physical.memory (B+address) value} := by
  constructor
  · exact h.registers
  · exact h.indices
  · exact h.base_value
  · intro a
    by_cases ha : a=address
    · subst a;simp
    · have hPhysical : B+a≠B+address := fun he=>ha (Nat.add_left_cancel he)
      simpa only [Function.update_of_ne ha,Function.update_of_ne hPhysical] using h.memory a

theorem translated_write_prefix (B address : ℕ) (value : ℝ) (memory : ℕ → ℝ)
    (a : ℕ) (ha : a<B) : Function.update memory (B+address) value a=memory a := by
  exact Function.update_of_ne (by omega : a≠B+address) _ _

end NLAMemoryBaseCompiler
end
