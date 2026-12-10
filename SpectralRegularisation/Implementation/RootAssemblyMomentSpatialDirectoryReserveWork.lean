module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode

def gramDirectoryPort (side:Bool):ℕ:=if side then 190523 else 190520
def directoryWordCount (T k:ℕ):ℕ:=12*((T+1)*k)
def descriptorAddress (ptr k level first:ℕ):ℕ:=ptr+12*(level*k+first)

def allocateGramDirectories:List Assignment:=[
  .literal 190528 0,.literal 190527 1,.literal 190529 12,.add 190522 187462 190528,
  .add 190526 190302 190527,.mul 190526 190526 190522,.mul 190526 190529 190526,
  .add 190520 31 190528,.add 190523 190520 190526,.add 31 190523 190526]

theorem allocate_gram_directories (a:MachineState)(pc:a.pc=0)(k T:ℕ)(size:a.indices 187462=k)(depth:a.indices 190302=T):
    let f:=run allocateGramDirectories a
    execute (program allocateGramDirectories) 10 a=some f ∧ Halted (program allocateGramDirectories) f ∧
    f.indices 190522=k ∧ f.indices 190520=a.indices 31 ∧ f.indices 190523=a.indices 31+directoryWordCount T k ∧
    f.indices 31=a.indices 31+2*directoryWordCount T k ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    (∀i,i∉allocateGramDirectories.map destination → f.indices i=a.indices i):=by
  intro f
  obtain ⟨ex,hh,_⟩:=program_correct allocateGramDirectories a pc
  refine ⟨ex,hh,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | simp [f,allocateGramDirectories,run,applyAssignment,destination,value,size,depth,directoryWordCount,two_mul,Nat.add_assoc])
  intro i hi;apply run_index_outside;intro z hz eq;exact hi (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

def gramRecordAddressArgs (side:Bool):List Assignment:=[.literal 190529 12,.mul 190527 190345 190522,
  .add 190527 190527 190521,.mul 190527 190529 190527,.add 190526 (gramDirectoryPort side) 190527]
theorem gram_descriptor_address (side:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (gramRecordAddressArgs side) a
    execute (program (gramRecordAddressArgs side)) 5 a=some f ∧ Halted (program (gramRecordAddressArgs side)) f ∧
    f.indices 190526=descriptorAddress (a.indices (gramDirectoryPort side)) (a.indices 190522) (a.indices 190345) (a.indices 190521) ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ (∀i,i∉[190526,190527,190529] → f.indices i=a.indices i):=by
  intro f
  obtain ⟨ex,hh,_⟩:=program_correct (gramRecordAddressArgs side) a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [f,gramRecordAddressArgs,gramDirectoryPort,descriptorAddress,run,applyAssignment,destination,value]
  · intro i hi;apply run_index_outside;intro z hz eq
    have no:i∉(gramRecordAddressArgs side).map destination:=by simpa [gramRecordAddressArgs,destination,or_assoc,or_comm,or_left_comm] using hi
    exact no (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

theorem descriptor_slot_live {ptr k level first T:ℕ}(hl:level≤T)(hi:first<k):
    descriptorAddress ptr k level first+12≤ptr+directoryWordCount T k:=by
  have h:=Nat.mul_le_mul_right k (Nat.succ_le_succ hl);rw [Nat.succ_mul] at h
  change level*k+k≤(T+1)*k at h
  unfold descriptorAddress directoryWordCount;omega

theorem descriptor_slots_separate {ptr k a b i j:ℕ}(hi:i<k)(hj:j<k)(earlier:a<b ∨ a=b ∧ i<j):
    descriptorAddress ptr k a i+12≤descriptorAddress ptr k b j:=by
  unfold descriptorAddress
  rcases earlier with lt|⟨eq,lt⟩
  · have h:=Nat.mul_le_mul_right k (Nat.succ_le_of_lt lt);rw [Nat.succ_mul] at h;omega
  · subst b;omega
end NLARootBatch.MomentConstruction
end
