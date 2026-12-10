module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryReserveWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode

def productSlotSize (k q:ℕ):ℕ:=2*q+12*k
def productSlotIndex (k q h j beta:ℕ):ℕ:=(h*k+j)*q+beta
def productSlotAddress (base k q h j beta:ℕ):ℕ:=base+productSlotIndex k q h j beta*productSlotSize k q
def productSlabEnd (base k q levels:ℕ):ℕ:=base+((levels*k)*q)*productSlotSize k q

def allocateProductSlab:List Assignment:=[
  .literal 192209 0,.add 192200 31 192209,.add 192202 190524 192209,.add 192204 190522 192209,
  .add 192205 191111 192209,.literal 192208 2,.mul 192201 192208 192205,
  .literal 192208 12,.mul 192208 192208 192204,.add 192201 192201 192208,.mul 192206 192202 192204,
  .mul 192206 192206 192205,.mul 192208 192206 192201,.add 192203 192200 192208]
/-- Compute the complete reserved address interval; scanning opens and closes each slot and finally publishes its end. -/
theorem allocate_product_slab (a:MachineState)(pc:a.pc=0)(k q levels:ℕ)
    (size:a.indices 190522=k)(cols:a.indices 191111=q)(height:a.indices 190524=levels):
    let f:=run allocateProductSlab a
    execute (program allocateProductSlab) 14 a=some f ∧ Halted (program allocateProductSlab) f ∧
      f.indices 192200=a.indices 31 ∧ f.indices 192201=productSlotSize k q ∧ f.indices 192202=levels ∧
      f.indices 192204=k ∧ f.indices 192205=q ∧ f.indices 192206=(levels*k)*q ∧
      f.indices 192203=productSlabEnd (a.indices 31) k q levels ∧ f.indices 31=a.indices 31 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉allocateProductSlab.map destination → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct allocateProductSlab a pc
  refine ⟨ex,hh,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | simp [f,allocateProductSlab,run,applyAssignment,destination,value,size,cols,height,productSlabEnd,productSlotSize])
  intro i h;apply run_index_outside;intro op mem eq;exact h (List.mem_map.mpr ⟨op,mem,eq.symm⟩)

theorem product_slot_below_end {base k q levels h j beta:ℕ}(u:h<levels)(v:j<k)(b:beta<q):
    productSlotAddress base k q h j beta+productSlotSize k q≤productSlabEnd base k q levels:=by
  have dim:=Nat.mul_le_mul_right k u;rw [Nat.succ_mul] at dim
  have row:h*k+j<levels*k:=by omega
  have col:=Nat.mul_le_mul_right q row;rw [Nat.succ_mul] at col
  have idx:productSlotIndex k q h j beta<(levels*k)*q:=by unfold productSlotIndex;omega
  have bound:=Nat.mul_le_mul_right (productSlotSize k q) idx;rw [Nat.succ_mul] at bound
  unfold productSlotAddress productSlabEnd;omega

theorem product_actual_fits {k q rows cols:ℕ}(r:rows≤k)(c:cols≤k):
    2*q+6*cols+6*rows≤productSlotSize k q:=by unfold productSlotSize;omega
end NLARootBatch.MomentConstruction
end
