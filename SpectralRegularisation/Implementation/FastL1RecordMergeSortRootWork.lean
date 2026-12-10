module

public import SpectralRegularisation.Implementation.FastL1RecordMergeSortLoopWork

@[expose] public section

/-! Typed record port of RealMergeSortRoot (attributed existing control).
 Complete fixed79-entry record sorter from ordinary stored words and
arbitrary scratch. Reuses Mathlib List.merge and the uniqueness of a
pairwise-ordered permutation to identify the actual output with mergeSort.
Every pass, guard, index move, memory access and comparison is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeSortRoot
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergeSortProgram
  NLAFastL1RecordMergeSortLoop NLAMergePassSorted

theorem ready_frames (s : MachineState) :
    (readyState s).memory=s.memory ∧ (readyState s).registers=s.registers ∧
      ∀ i, (i<114320 ∨ 114373 ≤ i) → (readyState s).indices i=s.indices i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have h14 : i≠114370:=by omega
  have h15 : i≠114371:=by omega
  have h0 : i≠114350:=by omega
  have h2 : i≠114352:=by omega
  have h3 : i≠114353:=by omega
  have h1 : i≠114351:=by omega
  change Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 114370 0) 114371 1) 114350 (s.indices 114310))
    114352 (s.indices 114311)) 114353 (s.indices 114312)) 114351 1 i=_
  rw [Function.update_of_ne h1,Function.update_of_ne h3,Function.update_of_ne h2,
    Function.update_of_ne h0,Function.update_of_ne h15,Function.update_of_ne h14]

theorem sortProgram_correct (source destination : ℕ) (xs : List Record)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 114310=xs.length)
    (hSource : s.indices 114311=source) (hDestination : s.indices 114312=destination)
    (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length≤source ∨ source+3*xs.length≤destination) :
    ∃ ticks final, execute sortProgram ticks s=some final ∧ Halted sortProgram final ∧
      final.pc=78 ∧ ReadsRows final.memory (final.indices 114352)
        (xs.mergeSort (fun u v => decide (u≤v))) ∧
      (final.indices 114352=source ∨ final.indices 114352=destination) ∧
      (∀ x, (x<source ∨ source+3*xs.length≤x) →
        (x<destination ∨ destination+3*xs.length≤x) → final.memory x=s.memory x) ∧
      (∀ i, (i<114320 ∨ 114373 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧
      ticks≤Nat.clog 2 xs.length*(64*xs.length+7)+7 := by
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
    (source destination : ℕ) (xs : List Record) (s : MachineState) (hpc : s.pc=before.length)
    (hN : s.indices 114310=xs.length) (hSource : s.indices 114311=source)
    (hDestination : s.indices 114312=destination) (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length≤source ∨ source+3*xs.length≤destination) :
    ∃ ticks final, execute (embedProgram before sortProgram after stop) ticks s=some final ∧
      (embedProgram before sortProgram after stop)[final.pc]?=some stop ∧
      ReadsRows final.memory (final.indices 114352) (xs.mergeSort (fun u v => decide (u≤v))) ∧
      (final.indices 114352=source ∨ final.indices 114352=destination) ∧
      (∀ x, (x<source ∨ source+3*xs.length≤x) →
        (x<destination ∨ destination+3*xs.length≤x) → final.memory x=s.memory x) ∧
      (∀ i, (i<114320 ∨ 114373 ≤ i) → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧
      ticks≤Nat.clog 2 xs.length*(64*xs.length+7)+7 := by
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

end NLAFastL1RecordMergeSortRoot
end
