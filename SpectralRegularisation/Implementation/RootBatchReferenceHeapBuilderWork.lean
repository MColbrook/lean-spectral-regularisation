module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalHeapLinksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode
theorem build_heap_links (a:MachineState) (pc:a.pc=0) (H:ℕ) (keys:ℕ→ℝ)
    (P:a.indices 190365=2^H) (count:a.indices 180012=2^H-1)
    (leaves:∀ j,j<2^H → a.memory (a.indices 190362+(2^H+j))=keys j):
    ∃ t f,execute (countedGroups copyHeapLink) t a=some f ∧ Halted (countedGroups copyHeapLink) f ∧
      t≤10*(2^H-1)+4 ∧ HeapKeys H (a.indices 190362) keys f.memory ∧
      (∀ z,z<a.indices 190362+1 ∨ a.indices 190362+2^H≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉heapBuilderChanges → f.indices k=a.indices k) ∧ ∀ k,k≠190371 → f.registers k=a.registers k:=by
  let W:ℕ:=2^H
  let B:=a.indices 190362
  have initial:FilledHeapLinks W B a 0 (groupStart a):=by
    refine ⟨?_,?_,?_,?_⟩
    · intro i more small;omega
    · intro z _;exact congrFun (run_memory groupSetup a) z
    · intro k out;have h1:k≠181220:=by intro eq;subst k;exact out (by decide)
      have h2:k≠183048:=by intro eq;subst k;exact out (by decide)
      simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,h1,h2]
    · intro k _;exact congrFun (run_reals groupSetup a) k
  obtain ⟨times,s,_,_,_,state,ex,halt,cost⟩:=execute_counted_groups _ (W-1) _ _ (heap_link_step W B a P rfl) a pc count initial
  obtain ⟨links,mem,ix,rx⟩:=state
  have positive:0<W:=by dsimp [W];positivity
  have one:W-(W-1)=1:=by omega
  rw [one] at links mem
  have valid:HeapKeys H B keys s.memory:=by
    apply heap_keys_from_links
    · intro j cap
      exact (mem _ (Or.inr (by dsimp [W];omega))).trans (leaves j cap)
    · intro i lo hi;exact links i lo hi
  refine ⟨_,_,ex,halt,?_,valid,mem,ix,rx⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost
  change times.sum+2*(W-1)+4≤10*(W-1)+4
  omega
end NLARootBatch.MomentGeometry
end
