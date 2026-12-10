module

public import SpectralRegularisation.Implementation.RealMergeStepWork

@[expose] public section

/-! Complete merge-loop execution. Termination is derived from the two
remaining input lengths and every iteration costs at most eleven steps.
The output sequence is Lean's existing List.merge, with its standard
left-on-ties comparison. No output list, trace or clock certificate is
assumed. List.merge and its equations are attributed to Lean/Mathlib under
the pinned Apache 2.0 dependency records. The ordinary setup is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeLoop
open DeterministicSpectralRegularisation NLARealMergeMachine NLARealMergeMemory
  NLARealMergeData NLARealMergeStep

theorem merge_suffix_correct (xs ys : List ℝ) (left right destination k : ℕ)
    (s : MachineState) (hpc : s.pc=9)
    (hData : MergeData xs ys left right destination k s)
    (hSeparateL : destination+(xs.length+ys.length) ≤ left ∨ left+xs.length ≤ destination)
    (hSeparateR : destination+(xs.length+ys.length) ≤ right ∨ right+ys.length ≤ destination) :
    ∃ ticks final, execute mergeProgram ticks s=some final ∧ Halted mergeProgram final ∧
      final.memory=writeList s.memory destination (List.merge xs ys (fun u v => decide (u≤v))) ∧
      ticks ≤ 11*(xs.length+ys.length)+1 := by
  have hOriginal:=hData
  rcases hData with ⟨hL,hR,hD,hEL,hER,hK,hTotal,hOne,hReadL,hReadR⟩
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      have he:=exhausted_execute s hpc (by simpa only [List.length_nil,Nat.add_zero] using hTotal.le.trans hK.ge)
      exact ⟨1,{s with pc:=22},he,merge_halted _ rfl,by simp [writeList],by simp⟩
    | cons y ys =>
      have hy : s.memory right=y:=reads_head _ _ _ _ hReadR
      have hMore : s.indices 7 < s.indices 8 := by
        simp only [List.length_nil,List.length_cons] at hTotal
        omega
      have heStep:=right_only_step s hpc hMore (by simpa using hEL.le.trans hL.ge) hOne
      have hNext:=data_advance_right y [] ys left right destination k s hOriginal hSeparateL hSeparateR
      obtain ⟨ticks,final,he,hh,hm,ht⟩:=merge_suffix_correct [] ys left (right+1)
        (destination+1) (k+1) (advanceRight s) rfl hNext (by
          simp only [List.length_nil,List.length_cons] at hSeparateL ⊢
          omega) (by
          simp only [List.length_nil,List.length_cons] at hSeparateR ⊢
          omega)
      refine ⟨7+ticks,final,?_,hh,?_,?_⟩
      · rw [execute_add,heStep,Option.bind_some]
        exact he
      · simpa only [List.nil_merge,writeList,advanceRight,rightEmitted,hD,hR,hy] using hm
      · simp only [List.length_nil,List.length_cons] at ht ⊢
        omega
  | cons x xs =>
    have hx : s.memory left=x:=reads_head _ _ _ _ hReadL
    have hLeft : s.indices 2 < s.indices 5 := by
      simp only [List.length_cons] at hEL
      omega
    cases ys with
    | nil =>
      have hMore : s.indices 7 < s.indices 8 := by
        simp only [List.length_nil,List.length_cons] at hTotal
        omega
      have heStep:=left_only_step s hpc hMore hLeft (by simpa using hER.le.trans hR.ge) hOne
      have hNext:=data_advance_left x xs [] left right destination k s hOriginal hSeparateL hSeparateR
      obtain ⟨ticks,final,he,hh,hm,ht⟩:=merge_suffix_correct xs [] (left+1) right
        (destination+1) (k+1) (advanceLeft s) rfl hNext (by
          simp only [List.length_nil,List.length_cons] at hSeparateL ⊢
          omega) (by
          simp only [List.length_nil,List.length_cons] at hSeparateR ⊢
          omega)
      refine ⟨8+ticks,final,?_,hh,?_,?_⟩
      · rw [execute_add,heStep,Option.bind_some]
        exact he
      · simpa only [List.merge_right,writeList,advanceLeft,leftEmitted,hD,hL,hx] using hm
      · simp only [List.length_nil,List.length_cons] at ht ⊢
        omega
    | cons y ys =>
      have hy : s.memory right=y:=reads_head _ _ _ _ hReadR
      have hRight : s.indices 3 < s.indices 6 := by
        simp only [List.length_cons] at hER
        omega
      have hMore : s.indices 7 < s.indices 8 := by
        simp only [List.length_cons] at hTotal
        omega
      have hLoaded:=data_loadedBoth (x::xs) (y::ys) left right destination k s hOriginal
      by_cases hxy : x≤y
      · have heStep:=left_both_step s hpc hMore hLeft hRight hOne (by
          simpa only [hL,hR,hx,hy] using hxy)
        have hNext:=data_advance_left x xs (y::ys) left right destination k
          (loadedBoth s) hLoaded hSeparateL hSeparateR
        obtain ⟨ticks,final,he,hh,hm,ht⟩:=merge_suffix_correct xs (y::ys) (left+1) right
          (destination+1) (k+1) (advanceLeft (loadedBoth s)) rfl hNext (by
            simp only [List.length_cons] at hSeparateL ⊢
            omega) (by
            simp only [List.length_cons] at hSeparateR ⊢
            omega)
        refine ⟨11+ticks,final,?_,hh,?_,?_⟩
        · rw [execute_add,heStep,Option.bind_some]
          exact he
        · have hMerge : List.merge (x::xs) (y::ys) (fun u v => decide (u≤v))=
              x::List.merge xs (y::ys) (fun u v => decide (u≤v)) := by
            simp [List.cons_merge_cons,hxy]
          rw [hMerge,writeList]
          simpa only [advanceLeft,leftEmitted,loadedBoth,hD,hL,hx] using hm
        · simp only [List.length_cons] at ht ⊢
          omega
      · have heStep:=right_both_step s hpc hMore hLeft hRight hOne (by
          simpa only [hL,hR,hx,hy] using lt_of_not_ge hxy)
        have hNext:=data_advance_right y (x::xs) ys left right destination k
          (loadedBoth s) hLoaded hSeparateL hSeparateR
        obtain ⟨ticks,final,he,hh,hm,ht⟩:=merge_suffix_correct (x::xs) ys left (right+1)
          (destination+1) (k+1) (advanceRight (loadedBoth s)) rfl hNext (by
            simp only [List.length_cons] at hSeparateL ⊢
            omega) (by
            simp only [List.length_cons] at hSeparateR ⊢
            omega)
        refine ⟨11+ticks,final,?_,hh,?_,?_⟩
        · rw [execute_add,heStep,Option.bind_some]
          exact he
        · have hMerge : List.merge (x::xs) (y::ys) (fun u v => decide (u≤v))=
              y::List.merge (x::xs) ys (fun u v => decide (u≤v)) := by
            simp [List.cons_merge_cons,hxy]
          rw [hMerge,writeList]
          simpa only [advanceRight,rightEmitted,loadedBoth,hD,hR,hy] using hm
        · simp only [List.length_cons] at ht ⊢
          omega
termination_by xs.length+ys.length
decreasing_by
  all_goals simp_wf
  all_goals simp_all only [List.length_nil,List.length_cons]
  all_goals omega

end NLARealMergeLoop
end
