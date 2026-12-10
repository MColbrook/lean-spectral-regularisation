module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSlabWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode
def openProductSlot:List Assignment:=[.mul 192208 190345 192204,.add 192208 192208 190521,.mul 192208 192208 192205,.add 192208 192208 191112,.mul 192208 192208 192201,.add 31 192200 192208]
theorem open_product_slot (a:MachineState)(pc:a.pc=0):
    let f:=run openProductSlot a
    execute (program openProductSlot) 6 a=some f ∧ Halted (program openProductSlot) f ∧
      f.indices 31=a.indices 192200+productSlotIndex (a.indices 192204) (a.indices 192205) (a.indices 190345) (a.indices 190521) (a.indices 191112)*a.indices 192201 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i≠31 → i≠192208 → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct openProductSlot a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,openProductSlot,run,applyAssignment,destination,value,productSlotIndex]
  · intro i no no2;simp [f,openProductSlot,run,applyAssignment,destination,value,Function.update_apply,no,no2]
theorem product_slot_order {k q h j beta h' j' beta' base:ℕ}(jok:j<k)(bok:beta<q)
    (next:h<h' ∨ h=h' ∧ j<j' ∨ h=h' ∧ j=j' ∧ beta<beta'):
    productSlotAddress base k q h j beta+productSlotSize k q≤productSlotAddress base k q h' j' beta':=by
  have seq:productSlotIndex k q h j beta<productSlotIndex k q h' j' beta':=by
    unfold productSlotIndex
    rcases next with low|⟨eq,small⟩|⟨eq,ej,eb⟩
    · have v:=Nat.mul_le_mul_right k low;rw [Nat.succ_mul] at v
      have step:h*k+j<h'*k+j':=by omega
      have w:=Nat.mul_le_mul_right q step;rw [Nat.succ_mul] at w;omega
    · subst h';have step:h*k+j<h*k+j':=by omega
      have w:=Nat.mul_le_mul_right q step;rw [Nat.succ_mul] at w;omega
    · subst h';subst j';omega
  have step:=Nat.mul_le_mul_right (productSlotSize k q) seq;rw [Nat.succ_mul] at step
  unfold productSlotAddress;omega
end NLARootBatch.MomentConstruction
end
