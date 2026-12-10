module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductFromSavedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
def bumpProductColumn:List Assignment:=[.literal 192209 1,.add 191112 191112 192209]
def cachedProductColumn (side:Bool):=sequenceProgram (singleCachedProduct side) (program bumpProductColumn)
def zeroProductColumn:List Assignment:=[.literal 191112 0]
theorem bump_product_column (a:MachineState)(pc:a.pc=0):
    let f:=run bumpProductColumn a
    execute (program bumpProductColumn) 2 a=some f ∧ Halted (program bumpProductColumn) f ∧
      f.indices 191112=a.indices 191112+1 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i≠191112 → i≠192209 → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct bumpProductColumn a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,bumpProductColumn,run,applyAssignment,destination,value]
  · intro i x y;simp [f,bumpProductColumn,run,applyAssignment,destination,value,Function.update_apply,x,y]
theorem slot_next_column (base k q h j beta:ℕ):productSlotAddress base k q h j (beta+1)=productSlotAddress base k q h j beta+productSlotSize k q:=by
  unfold productSlotAddress productSlotIndex;ring
theorem product_stored_live {B q w rows:ℕ}:B+2*q+6*w+4*rows+2*rows≤B+2*q+6*w+6*rows:=by omega
end NLARootBatch.MomentConstruction
end
