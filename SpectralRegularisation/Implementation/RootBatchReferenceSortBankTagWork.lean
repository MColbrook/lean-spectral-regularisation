module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLookupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
/-- Heap position zero is unused by both complete binary tree searches.
It stores one Boolean so that later queries reopen whichever of the
merge-sort's two physical banks actually contains the sorted records. -/
def storeSortBankTag:Program:=[.indexBranchLT 114311 114352 1 2,.literal 190460 1 3,.literal 190460 0 3,.write 190362 190460 4,.halt]
def sortBankTagged (a:MachineState) (v:ℝ):MachineState:=
  {a with pc:=4,registers:=Function.update a.registers 190460 v,memory:=Function.update a.memory (a.indices 190362) v}
theorem heap_keys_after_tag {H B:ℕ} {keys mem:ℕ→ℝ} (valid:HeapKeys H B keys mem) (tag:ℝ):
    HeapKeys H B keys (Function.update mem B tag):=by
  intro level fit j cap
  have power:0<(2:ℕ)^level:=by positivity
  rw [Function.update_of_ne (show B+(2^level+j)≠B by omega)]
  exact valid level fit j cap

theorem store_sort_bank_tag (a:MachineState) (pc:a.pc=0) (n:ℕ)
    (choice:a.indices 114352=a.indices 114311 ∨ a.indices 114352=a.indices 114311+3*n):
    ∃ f,execute storeSortBankTag 3 a=some f ∧ Halted storeSortBankTag f ∧ f.indices=a.indices ∧
      ((f.memory (a.indices 190362)=0 ∧ a.indices 114352=a.indices 114311) ∨
       (f.memory (a.indices 190362)=1 ∧ a.indices 114352=a.indices 114311+3*n)) ∧
      (∀ y,y≠a.indices 190362 → f.memory y=a.memory y) ∧
      (∀ H keys,HeapKeys H (a.indices 190362) keys a.memory → HeapKeys H (a.indices 190362) keys f.memory) ∧
      ∀ k,k≠190460 → f.registers k=a.registers k:=by
  by_cases hi:a.indices 114311<a.indices 114352
  · refine ⟨sortBankTagged a 1,?_,rfl,rfl,Or.inr ⟨by simp [sortBankTagged],?_⟩,?_,?_,?_⟩
    · simp [execute,step,storeSortBankTag,sortBankTagged,pc,hi]
    · rcases choice with eq|eq
      · omega
      · exact eq
    · intro y hy;simp [sortBankTagged,Function.update_apply,hy]
    · intro H keys prior;exact heap_keys_after_tag prior _
    · intro k h;simp [sortBankTagged,Function.update_apply,h]
  · have ptr:a.indices 114352=a.indices 114311:=by omega
    refine ⟨sortBankTagged a 0,?_,rfl,rfl,Or.inl ⟨by simp [sortBankTagged],ptr⟩,?_,?_,?_⟩
    · simp [execute,step,storeSortBankTag,sortBankTagged,pc,hi]
    · intro y hy;simp [sortBankTagged,Function.update_apply,hy]
    · intro H keys prior;exact heap_keys_after_tag prior _
    · intro k h;simp [sortBankTagged,Function.update_apply,h]
end NLARootBatch.MomentGeometry
end
