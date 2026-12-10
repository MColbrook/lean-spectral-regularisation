module

public import SpectralRegularisation.Implementation.FastL1RecordMergeCellWork

@[expose] public section

/-! Complete typed record merge loop. This ports the checked scalar
RealMergeLoop induction, with actual three-word cells charged afresh.
Lean's List.merge supplies the existing left-on-ties merge semantics. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeData NLAFastL1RecordMergeGuard
  NLAFastL1RecordMergeCell

theorem merge_suffix_correct (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (hp : s.pc=12) (h : Data xs ys left right destination k s)
    (hSepL : destination+3*(xs.length+ys.length) ≤ left ∨ left+3*xs.length ≤ destination)
    (hSepR : destination+3*(xs.length+ys.length) ≤ right ∨ right+3*ys.length ≤ destination) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ Halted mergeProgram final ∧
      final.memory=writeRows s.memory destination (List.merge xs ys (fun u v=>decide (u≤v))) ∧
      ticks ≤ 32*(xs.length+ys.length)+1 := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      have hDone : s.indices 114335 ≤ s.indices 114336:=by
        rw [h.total,h.counter];simp
      exact ⟨1,{s with pc:=46},exhausted_execute s hp hDone,halted _ rfl,
        by simp [writeRows_nil],by simp⟩
    | cons y ys =>
      obtain ⟨t,b,he,ht,hpc,hNext,hm⟩:=right_only y ys left right destination k s hp h hSepL hSepR
      obtain ⟨u,final,hf,hh,hMem,hTime⟩:=merge_suffix_correct [] ys left (right+3)
        (destination+3) (k+1) b hpc hNext (by
          simp only [List.length_nil,List.length_cons] at hSepL ⊢;omega) (by
          simp only [List.length_nil,List.length_cons] at hSepR ⊢;omega)
      refine ⟨t+u,final,?_,hh,?_,?_⟩
      · rw [execute_add,he,Option.bind_some];exact hf
      · rw [hm] at hMem
        rw [List.nil_merge] at hMem ⊢
        rw [writeRows_cons]
        exact hMem
      · simp only [List.length_nil,List.length_cons] at hTime ⊢;omega
  | cons x xs =>
    cases ys with
    | nil =>
      obtain ⟨t,b,he,ht,hpc,hNext,hm⟩:=left_only x xs left right destination k s hp h hSepL hSepR
      obtain ⟨u,final,hf,hh,hMem,hTime⟩:=merge_suffix_correct xs [] (left+3) right
        (destination+3) (k+1) b hpc hNext (by
          simp only [List.length_nil,List.length_cons] at hSepL ⊢;omega) (by
          simp only [List.length_nil,List.length_cons] at hSepR ⊢;omega)
      refine ⟨t+u,final,?_,hh,?_,?_⟩
      · rw [execute_add,he,Option.bind_some];exact hf
      · rw [hm] at hMem
        rw [List.merge_right] at hMem ⊢
        rw [writeRows_cons]
        exact hMem
      · simp only [List.length_nil,List.length_cons] at hTime ⊢;omega
    | cons y ys =>
      by_cases hxy : x ≤ y
      · obtain ⟨t,b,he,ht,hpc,hNext,hm⟩:=left_both x y xs ys left right destination k s hp h hSepL hSepR hxy
        obtain ⟨u,final,hf,hh,hMem,hTime⟩:=merge_suffix_correct xs (y::ys) (left+3) right
          (destination+3) (k+1) b hpc hNext (by
            simp only [List.length_cons] at hSepL ⊢;omega) (by
            simp only [List.length_cons] at hSepR ⊢;omega)
        refine ⟨t+u,final,?_,hh,?_,?_⟩
        · rw [execute_add,he,Option.bind_some];exact hf
        · rw [hm] at hMem
          have hMerge : List.merge (x::xs) (y::ys) (fun u v=>decide (u≤v))=
              x::List.merge xs (y::ys) (fun u v=>decide (u≤v)):=by
            simp [List.cons_merge_cons,hxy]
          rw [hMerge,writeRows_cons]
          exact hMem
        · simp only [List.length_cons] at hTime ⊢;omega
      · obtain ⟨t,b,he,ht,hpc,hNext,hm⟩:=right_both x y xs ys left right destination k s hp h hSepL hSepR hxy
        obtain ⟨u,final,hf,hh,hMem,hTime⟩:=merge_suffix_correct (x::xs) ys left (right+3)
          (destination+3) (k+1) b hpc hNext (by
            simp only [List.length_cons] at hSepL ⊢;omega) (by
            simp only [List.length_cons] at hSepR ⊢;omega)
        refine ⟨t+u,final,?_,hh,?_,?_⟩
        · rw [execute_add,he,Option.bind_some];exact hf
        · rw [hm] at hMem
          have hMerge : List.merge (x::xs) (y::ys) (fun u v=>decide (u≤v))=
              y::List.merge (x::xs) ys (fun u v=>decide (u≤v)):=by
            simp [List.cons_merge_cons,hxy]
          rw [hMerge,writeRows_cons]
          exact hMem
        · simp only [List.length_cons] at hTime ⊢;omega
termination_by xs.length+ys.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_nil,List.length_cons]
  all_goals omega

end NLAFastL1RecordMergeLoop
end
