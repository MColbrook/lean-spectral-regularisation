module

public import SpectralRegularisation.Implementation.FastL1RecordMergeSortTransitionWork

@[expose] public section

/-! Typed record port of RealMergeSortLoop (attributed existing control).
 Correctness and level count for the fixed bottom-up sorter. The fuel
below is only a proof parameter bounding the executed width-doubling loop;
neither fuel, a logarithm nor an output list is a runtime input. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeSortLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergeSortProgram
  NLAFastL1RecordMergeSortTransition NLAMergePass NLAMergePassSorted

def SortResult (source destination : ℕ) (initial : MachineState) (xs : List Record)
    (final : MachineState) (ys : List Record) : Prop :=
  ys.Pairwise (· ≤ ·) ∧ ys.Perm xs ∧ ReadsRows final.memory (final.indices 114352) ys ∧
  final.indices 114350=xs.length ∧ (final.indices 114352=source ∨ final.indices 114352=destination) ∧
  (∀ x, (x<source ∨ source+3*xs.length≤x) →
    (x<destination ∨ destination+3*xs.length≤x) → final.memory x=initial.memory x) ∧
  (∀ i, (i<114320 ∨ 114373 ≤ i) → final.indices i=initial.indices i) ∧
  (∀ i, 6 ≤ i → final.registers i=initial.registers i)

theorem sort_done (width source destination : ℕ) (xs : List Record)
    (hRuns : RunsSorted width xs) (hEnd : xs.length≤width)
    (s : MachineState) (hpc : s.pc=6) (hN : s.indices 114350=xs.length)
    (hW : s.indices 114351=width) (hSource : s.indices 114352=source)
    (hRead : ReadsRows s.memory source xs) :
    ∃ final, execute sortProgram 1 s=some final ∧ Halted sortProgram final ∧
      final.pc=78 ∧ SortResult source destination s xs final xs := by
  refine ⟨{s with pc:=78},guard_false s hpc (by rw [hW,hN];omega),sort_halted _ rfl,rfl,?_⟩
  refine ⟨runsSorted_of_width_ge width xs hRuns hEnd,List.Perm.refl _,?_,hN,Or.inl hSource,?_,?_,?_⟩
  · change ReadsRows s.memory (s.indices 114352) xs
    rw [hSource]
    exact hRead
  · intro x hS hD;rfl
  · intro i hi;rfl
  · intro i hi;rfl

theorem sort_suffix_correct (fuel width source destination : ℕ) (xs : List Record)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=6) (hZero : s.indices 114370=0)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hRead : ReadsRows s.memory source xs) (hRuns : RunsSorted width xs)
    (hCover : xs.length≤width*2^fuel)
    (hSeparate : destination+3*xs.length≤source ∨ source+3*xs.length≤destination) :
    ∃ ticks final ys, execute sortProgram ticks s=some final ∧ Halted sortProgram final ∧
      final.pc=78 ∧ SortResult source destination s xs final ys ∧
      ticks≤fuel*(64*xs.length+7)+1 := by
  induction fuel generalizing width source destination xs s with
  | zero =>
    have hEnd : xs.length≤width:=by simpa using hCover
    obtain ⟨final,he,hh,hpcF,hR⟩:=sort_done width source destination xs hRuns hEnd s hpc hN hW hSource hRead
    exact ⟨1,final,xs,he,hh,hpcF,hR,by omega⟩
  | succ fuel ih =>
    by_cases h : width<xs.length
    · let guarded : MachineState:={s with pc:=7}
      have heGuard : execute sortProgram 1 s=some guarded:=guard_true s hpc (by rw [hW,hN];exact h)
      obtain ⟨tp,passed,hePass,hpcPass,hmPass,hNPass,hWPass,hSPass,hDPass,hZPass,hReadPass,hOutPass,hIPass,hRPass,htPass⟩:=
        sort_pass_correct width source destination xs hWidth guarded rfl hZero hN hW hSource hDestination hRead hSeparate
      have hRunsNext : RunsSorted (width+width) (mergePass width xs):=
        mergePass_runsSorted width xs hWidth hRuns
      have hProduct : width*2^(fuel+1)=(width+width)*2^fuel := by
        rw [pow_succ]
        ring
      have hCoverNext : (mergePass width xs).length≤(width+width)*2^fuel := by
        rw [mergePass_length,←hProduct]
        exact hCover
      have hSeparateNext : source+3*(mergePass width xs).length≤destination ∨
          destination+3*(mergePass width xs).length≤source := by
        simpa only [mergePass_length,or_comm] using hSeparate
      obtain ⟨tr,final,ys,heRest,hh,hpcFinal,hResult,htRest⟩:=
        ih (width+width) destination source (mergePass width xs) (by omega) passed hpcPass hZPass
          (by simpa only [mergePass_length] using hNPass) hWPass hSPass hDPass hReadPass hRunsNext hCoverNext hSeparateNext
      rcases hResult with ⟨hSorted,hPerm,hReadFinal,hNFinal,hPtr,hMemFinal,hIFinal,hRFinal⟩
      refine ⟨1+(tp+tr),final,ys,?_,hh,hpcFinal,?_,?_⟩
      · rw [execute_add,heGuard,Option.bind_some,execute_add,hePass,Option.bind_some]
        exact heRest
      · refine ⟨hSorted,hPerm.trans (mergePass_perm width xs),hReadFinal,?_,Or.symm hPtr,?_,?_,?_⟩
        · simpa only [mergePass_length] using hNFinal
        · intro x hS hD
          exact (hMemFinal x (by simpa only [mergePass_length] using hD)
            (by simpa only [mergePass_length] using hS)).trans (hOutPass x hD)
        · intro i hi
          exact (hIFinal i hi).trans (hIPass i hi)
        · intro i hi
          exact (hRFinal i hi).trans (hRPass i hi)
      · simp only [mergePass_length] at htRest
        calc
          1+(tp+tr) ≤ 1+((64*xs.length+6)+(fuel*(64*xs.length+7)+1)) :=
            Nat.add_le_add_left (Nat.add_le_add htPass htRest) 1
          _ = (fuel+1)*(64*xs.length+7)+1 := by ring
    · obtain ⟨final,he,hh,hpcF,hR⟩:=sort_done width source destination xs hRuns (by omega) s hpc hN hW hSource hRead
      exact ⟨1,final,xs,he,hh,hpcF,hR,by omega⟩

end NLAFastL1RecordMergeSortLoop
end
