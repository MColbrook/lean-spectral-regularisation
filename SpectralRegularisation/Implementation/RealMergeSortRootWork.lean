module

public import SpectralRegularisation.Implementation.RealMergeSortLoopWork

@[expose] public section

/-! Complete fixed53-entry real sorter from ordinary stored words and
arbitrary scratch. Reuses Mathlib List.merge and the uniqueness of a
pairwise-ordered permutation to identify the actual output with mergeSort.
Every pass, guard, index move, memory access and comparison is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeSortRoot
open DeterministicSpectralRegularisation NLARealMergeMemory NLARealMergeSortProgram
  NLARealMergeSortLoop NLAMergePassSorted

theorem ready_frames (s : MachineState) :
    (readyState s).memory=s.memory ∧ (readyState s).registers=s.registers ∧
      ∀ i, ((20 ≤ i ∧ i < 5000) ∨ 5017 ≤ i) → (readyState s).indices i=s.indices i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have h14 : i≠5014:=by omega
  have h15 : i≠5015:=by omega
  have h0 : i≠5000:=by omega
  have h2 : i≠5002:=by omega
  have h3 : i≠5003:=by omega
  have h1 : i≠5001:=by omega
  change Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 5014 0) 5015 1) 5000 (s.indices 0))
    5002 (s.indices 15)) 5003 (s.indices 16)) 5001 1 i=_
  rw [Function.update_of_ne h1,Function.update_of_ne h3,Function.update_of_ne h2,
    Function.update_of_ne h0,Function.update_of_ne h15,Function.update_of_ne h14]

theorem sortProgram_correct (source destination : ℕ) (xs : List ℝ)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=xs.length)
    (hSource : s.indices 15=source) (hDestination : s.indices 16=destination)
    (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length≤source ∨ source+xs.length≤destination) :
    ∃ ticks final, execute sortProgram ticks s=some final ∧ Halted sortProgram final ∧
      final.pc=52 ∧ Reads final.memory (final.indices 5002)
        (xs.mergeSort (fun u v => decide (u≤v))) ∧
      (final.indices 5002=source ∨ final.indices 5002=destination) ∧
      (∀ x, (x<source ∨ source+xs.length≤x) →
        (x<destination ∨ destination+xs.length≤x) → final.memory x=s.memory x) ∧
      (∀ i, ((20 ≤ i ∧ i < 5000) ∨ 5017 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      ticks≤Nat.clog 2 xs.length*(36*xs.length+7)+7 := by
  let prepared : MachineState:=readyState s
  have heSetup : execute sortProgram 6 s=some prepared:=setup_execute s hpc
  have hCover : xs.length≤1*2^(Nat.clog 2 xs.length) := by
    simpa only [Nat.one_mul] using (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
  obtain ⟨ticks,final,ys,he,hh,hpcFinal,hResult,ht⟩:=
    sort_suffix_correct (Nat.clog 2 xs.length) 1 source destination xs (by decide) prepared rfl
      (by simp [prepared,readyState]) (by simp [prepared,readyState,hN])
      (by simp [prepared,readyState]) (by simp [prepared,readyState,hSource])
      (by simp [prepared,readyState,hDestination]) hRead (runsSorted_one xs) hCover hSeparate
  rcases hResult with ⟨hSorted,hPerm,hReadFinal,hNFinal,hPtr,hMemory,hIndex,hReal⟩
  have hOutput : ys=xs.mergeSort (fun u v => decide (u≤v)) :=
    (hPerm.trans (List.mergeSort_perm xs _).symm).eq_of_pairwise'
      hSorted (List.pairwise_mergeSort' (· ≤ ·) xs)
  refine ⟨6+ticks,final,?_,hh,hpcFinal,?_,hPtr,hMemory,?_,hReal,by omega⟩
  · rw [execute_add,heSetup,Option.bind_some]
    exact he
  · rw [←hOutput]
    exact hReadFinal
  · intro i hi
    exact (hIndex i hi).trans ((ready_frames s).2.2 i hi)

theorem sort_in_caller (before after : Program) (stop : Instruction)
    (source destination : ℕ) (xs : List ℝ) (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 0=xs.length) (hSource : s.indices 15=source)
    (hDestination : s.indices 16=destination) (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length≤source ∨ source+xs.length≤destination) :
    ∃ ticks final, execute (embedProgram before sortProgram after stop) ticks s=some final ∧
      (embedProgram before sortProgram after stop)[final.pc]?=some stop ∧
      Reads final.memory (final.indices 5002) (xs.mergeSort (fun u v => decide (u≤v))) ∧
      (final.indices 5002=source ∨ final.indices 5002=destination) ∧
      (∀ x, (x<source ∨ source+xs.length≤x) →
        (x<destination ∨ destination+xs.length≤x) → final.memory x=s.memory x) ∧
      (∀ i, ((20 ≤ i ∧ i < 5000) ∨ 5017 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      ticks≤Nat.clog 2 xs.length*(36*xs.length+7)+7 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hhpc,hReadF,hPtr,hOut,hI,hR,ht⟩:=
    sortProgram_correct source destination xs initial rfl hN hSource hDestination hRead hSeparate
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before sortProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before sortProgram after stop result hh,hReadF,hPtr,hOut,hI,hR,ht⟩

end NLARealMergeSortRoot
end
