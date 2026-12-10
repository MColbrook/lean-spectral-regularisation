module

public import SpectralRegularisation.Implementation.RealMergePassChunkWork
public import SpectralRegularisation.Implementation.MergePassSortedWork

@[expose] public section

/-! Termination and linear operation count for the actual fixed merge-pass
loop. Its complete output is the mathematical adjacent-run merge pass;
there is no supplied output, trace or iteration-count assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassLoop
open DeterministicSpectralRegularisation NLARealMergeMemory NLARealMergePassSetup
  NLARealMergePassGeometry NLARealMergePassProgram NLARealMergePassChunk NLAMergePass

theorem pass_suffix_correct (width source destination offset : ℕ) (xs : List ℝ)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=1) (hOffset : offset ≤ xs.length)
    (hN : s.indices 5000=xs.length) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hOff : s.indices 5004=offset) (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ final.pc=41 ∧ Halted passProgram final ∧
      final.memory=writeList s.memory (destination+offset) (mergePass width (xs.drop offset)) ∧
      final.indices 5004=xs.length ∧
      (∀ i, (20 ≤ i ∧ i < 5010 ∧ i≠5004) ∨ 5014 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      Reads final.memory source xs ∧ ticks ≤ 36*(xs.length-offset)+1 := by
  by_cases h : offset<xs.length
  · let guarded : MachineState:={s with pc:=2}
    have heGuard : execute passProgram 1 s=some guarded :=
      pass_guard_true s hpc (by rw [hOff,hN];exact h)
    obtain ⟨tc,chunk,heChunk,hpcChunk,hmChunk,hOffChunk,hFrameChunk,hRealChunk,hReadChunk,htChunk⟩:=
      chunk_correct width source destination offset xs guarded rfl hOffset hN hW hSource hDestination hOff hRead hSeparate
    have hm:=middle_bounds xs.length width offset hOffset
    have hf:=finish_bounds xs.length width offset hOffset
    have hProgress:=finish_progress xs.length width offset hWidth h
    have hNChunk : chunk.indices 5000=xs.length:=
      (hFrameChunk 5000 (by omega)).trans hN
    have hWChunk : chunk.indices 5001=width:=
      (hFrameChunk 5001 (by omega)).trans hW
    have hSChunk : chunk.indices 5002=source:=
      (hFrameChunk 5002 (by omega)).trans hSource
    have hDChunk : chunk.indices 5003=destination:=
      (hFrameChunk 5003 (by omega)).trans hDestination
    obtain ⟨tr,final,heRest,hpcFinal,hHalt,hmRest,hOffFinal,hFrameRest,hRealRest,hReadFinal,htRest⟩:=
      pass_suffix_correct width source destination (finish xs.length width offset) xs hWidth chunk hpcChunk hf.2
        hNChunk hWChunk hSChunk hDChunk hOffChunk hReadChunk hSeparate
    have hBody : mergePass width (xs.drop offset)=pairWords width offset xs ++
        mergePass width (xs.drop (finish xs.length width offset)) := by
      simpa only [pairWords,leftWords,rightWords,middle,finish] using
        NLAMergePassSorted.mergePass_suffix_eq width offset xs hWidth h
    have hAddress : destination+offset+(pairWords width offset xs).length=
        destination+finish xs.length width offset := by
      rw [pairWords_length width offset xs hOffset]
      omega
    refine ⟨1+(tc+tr),final,?_,hpcFinal,hHalt,?_,hOffFinal,?_,?_,hReadFinal,?_⟩
    · rw [execute_add,heGuard,Option.bind_some,execute_add,heChunk,Option.bind_some]
      exact heRest
    · rw [hBody,writeList_append,hAddress]
      rw [hmRest,hmChunk]
    · intro i hi
      exact (hFrameRest i hi).trans (hFrameChunk i hi)
    · intro i hi
      exact (hRealRest i hi).trans (hRealChunk i hi)
    · omega
  · have hEnd : offset=xs.length:=by omega
    refine ⟨1,{s with pc:=41},pass_guard_false s hpc (by rw [hOff,hN];exact h),rfl,
      pass_halted _ rfl,?_,hOff.trans hEnd,?_,?_,hRead,by omega⟩
    · simp [hEnd,mergePass_nil,writeList]
    · intro i hi;rfl
    · intro i hi;rfl
termination_by xs.length-offset
decreasing_by
  have hProgress:=finish_progress xs.length width offset hWidth h
  have hf:=finish_bounds xs.length width offset hOffset
  omega

end NLARealMergePassLoop
end
