module

public import SpectralRegularisation.Implementation.FastL1RecordMergePassChunkWork
public import SpectralRegularisation.Implementation.MergePassSortedWork

@[expose] public section

/-! Typed record port of RealMergePassLoop (attributed existing induction).
Termination and linear operation count for the actual fixed merge-pass
loop. Its complete output is the mathematical adjacent-run merge pass;
there is no supplied output, trace or iteration-count assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergePassSetup
  NLAFastL1RecordMergePassGeometry NLAFastL1RecordMergePassProgram NLAFastL1RecordMergePassChunk NLAMergePass

theorem pass_suffix_correct (width source destination offset : ℕ) (xs : List Record)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=1) (hOffset : offset ≤ xs.length)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hOff : s.indices 114354=offset) (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ final.pc=67 ∧ Halted passProgram final ∧
      final.memory=writeRows s.memory (destination+3*offset) (mergePass width (xs.drop offset)) ∧
      final.indices 114354=xs.length ∧
      (∀ i, i<114320 ∨ (114343 ≤ i ∧ i < 114360 ∧ i≠114354) ∨ 114370 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧
      ReadsRows final.memory source xs ∧ ticks ≤ 64*(xs.length-offset)+1 := by
  by_cases h : offset<xs.length
  · let guarded : MachineState:={s with pc:=2}
    have heGuard : execute passProgram 1 s=some guarded :=
      pass_guard_true s hpc (by rw [hOff,hN];exact h)
    obtain ⟨tc,chunk,heChunk,hpcChunk,hmChunk,hOffChunk,hFrameChunk,hRealChunk,hReadChunk,htChunk⟩:=
      chunk_correct width source destination offset xs guarded rfl hOffset hN hW hSource hDestination hOff hRead hSeparate
    have hm:=NLARealMergePassGeometry.middle_bounds xs.length width offset hOffset
    have hf:=NLARealMergePassGeometry.finish_bounds xs.length width offset hOffset
    have hProgress:=NLARealMergePassGeometry.finish_progress xs.length width offset hWidth h
    have hNChunk : chunk.indices 114350=xs.length:=
      (hFrameChunk 114350 (by omega)).trans hN
    have hWChunk : chunk.indices 114351=width:=
      (hFrameChunk 114351 (by omega)).trans hW
    have hSChunk : chunk.indices 114352=source:=
      (hFrameChunk 114352 (by omega)).trans hSource
    have hDChunk : chunk.indices 114353=destination:=
      (hFrameChunk 114353 (by omega)).trans hDestination
    obtain ⟨tr,final,heRest,hpcFinal,hHalt,hmRest,hOffFinal,hFrameRest,hRealRest,hReadFinal,htRest⟩:=
      pass_suffix_correct width source destination (NLARealMergePassSetup.finish xs.length width offset) xs hWidth chunk hpcChunk hf.2
        hNChunk hWChunk hSChunk hDChunk hOffChunk hReadChunk hSeparate
    have hBody : mergePass width (xs.drop offset)=pairWords width offset xs ++
        mergePass width (xs.drop (NLARealMergePassSetup.finish xs.length width offset)) := by
      simpa only [pairWords,leftWords,rightWords,NLARealMergePassSetup.middle,NLARealMergePassSetup.finish] using
        NLAMergePassSorted.mergePass_suffix_eq width offset xs hWidth h
    have hAddress : destination+3*offset+3*(pairWords width offset xs).length=
        destination+3*NLARealMergePassSetup.finish xs.length width offset := by
      rw [pairWords_length width offset xs hOffset]
      omega
    refine ⟨1+(tc+tr),final,?_,hpcFinal,hHalt,?_,hOffFinal,?_,?_,hReadFinal,?_⟩
    · rw [execute_add,heGuard,Option.bind_some,execute_add,heChunk,Option.bind_some]
      exact heRest
    · rw [hBody,writeRows_append,hAddress]
      rw [hmRest,hmChunk]
    · intro i hi
      exact (hFrameRest i hi).trans (hFrameChunk i hi)
    · intro i hi
      exact (hRealRest i hi).trans (hRealChunk i hi)
    · omega
  · have hEnd : offset=xs.length:=by omega
    refine ⟨1,{s with pc:=67},pass_guard_false s hpc (by rw [hOff,hN];exact h),rfl,
      pass_halted _ rfl,?_,hOff.trans hEnd,?_,?_,hRead,by omega⟩
    · simp only [hEnd,List.drop_length,mergePass_nil,writeRows_nil]
    · intro i hi;rfl
    · intro i hi;rfl
termination_by xs.length-offset
decreasing_by
  have hProgress:=NLARealMergePassGeometry.finish_progress xs.length width offset hWidth h
  have hf:=NLARealMergePassGeometry.finish_bounds xs.length width offset hOffset
  omega

end NLAFastL1RecordMergePassLoop
end
