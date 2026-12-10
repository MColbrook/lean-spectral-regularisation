module

public import SpectralRegularisation.Implementation.RootBatchHeadPairAndCacheFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode
def leaseHeadArgs : List Assignment:=[.literal 3 0,.add 187480 187430 3,.add 187481 187431 3]
def leasedSlot (side:Bool):ℕ:=if side then 187481 else 187480
theorem save_head_pair (a:MachineState) (pc:a.pc=0):∃ f,execute (program leaseHeadArgs) 3 a=some f ∧ Halted (program leaseHeadArgs) f ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ (∀ side:Bool,f.indices (leasedSlot side)=a.indices (headSlot side)) ∧
    ∀ k,3<k → k≠187480 → k≠187481 → f.indices k=a.indices k:=by
  let f:=run leaseHeadArgs a
  obtain ⟨go,hh,_⟩:=program_correct leaseHeadArgs a pc
  refine ⟨f,go,hh,run_memory _ _,run_reals _ _,?_,?_⟩
  · intro side;cases side <;> simp [f,leasedSlot,headSlot,leaseHeadArgs,run,applyAssignment,value,destination]
  · intro k hi r l;apply run_index_outside;intro w hw h
    have no:k∉leaseHeadArgs.map destination:=by simp [leaseHeadArgs,destination];omega
    exact no (List.mem_map.mpr ⟨w,hw,h.symm⟩)
end NLARootBatch.ExactHead
end
