module

public import SpectralRegularisation.Implementation.FastL1RecordMergePassGeometryWork
public import SpectralRegularisation.Implementation.FastL1RecordMergePassProgramWork

@[expose] public section

/-! Three-word record port of RealMergePassChunk (attributed existing control).
Ordinary stored-array semantics and charged return for a single
iteration of the fixed merge pass. The actual clipped endpoints and list
contents are derived from the full source array. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassChunk
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergePassSetup
  NLAFastL1RecordMergePassGeometry NLAFastL1RecordMergePassProgram NLAFastL1RecordMergeRoot

def leftWords (width offset : ℕ) (xs : List Record) : List Record :=
  (xs.drop offset).take (NLARealMergePassSetup.middle xs.length width offset-offset)
def rightWords (width offset : ℕ) (xs : List Record) : List Record :=
  (xs.drop (NLARealMergePassSetup.middle xs.length width offset)).take
    (NLARealMergePassSetup.finish xs.length width offset-NLARealMergePassSetup.middle xs.length width offset)
def pairWords (width offset : ℕ) (xs : List Record) : List Record :=
  List.merge (leftWords width offset xs) (rightWords width offset xs)
    (fun u v => decide (u≤v))

theorem pairWords_length (width offset : ℕ) (xs : List Record) (h : offset ≤ xs.length) :
    (pairWords width offset xs).length=NLARealMergePassSetup.finish xs.length width offset-offset := by
  simp only [pairWords,List.length_merge,leftWords,rightWords,
    left_slice_length xs width offset h,right_slice_length xs width offset h]
  exact NLARealMergePassGeometry.span_sum xs.length width offset h

def returned (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 114354 (s.indices 114363+s.indices 114362)}

theorem chunk_correct (width source destination offset : ℕ) (xs : List Record)
    (s : MachineState) (hpc : s.pc=2) (hOffset : offset ≤ xs.length)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hOff : s.indices 114354=offset) (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ final.pc=1 ∧
      final.memory=writeRows s.memory (destination+3*offset) (pairWords width offset xs) ∧
      final.indices 114354=NLARealMergePassSetup.finish xs.length width offset ∧
      (∀ i, i<114320 ∨ (114343 ≤ i ∧ i < 114360 ∧ i≠114354) ∨ 114370 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧
      ReadsRows final.memory source xs ∧
      ticks ≤ 32*(NLARealMergePassSetup.finish xs.length width offset-offset)+30 := by
  let prepared : MachineState:={readyState s with pc:=20}
  have heArgs : execute passProgram 16 s=some prepared:=args_in_pass s hpc
  have hv:=ready_values xs.length width source destination offset s hN hW hSource hDestination hOff
  have hl : (leftWords width offset xs).length=NLARealMergePassSetup.middle xs.length width offset-offset :=
    left_slice_length xs width offset hOffset
  have hr : (rightWords width offset xs).length=NLARealMergePassSetup.finish xs.length width offset-NLARealMergePassSetup.middle xs.length width offset :=
    right_slice_length xs width offset hOffset
  have hPL : prepared.indices 114320=(leftWords width offset xs).length := hv.1.trans hl.symm
  have hPR : prepared.indices 114321=(rightWords width offset xs).length := hv.2.1.trans hr.symm
  have hRL : ReadsRows prepared.memory (source+3*offset) (leftWords width offset xs) :=
    reads_slice s.memory source xs offset (NLARealMergePassSetup.middle xs.length width offset-offset) hRead
  have hRR : ReadsRows prepared.memory (source+3*NLARealMergePassSetup.middle xs.length width offset) (rightWords width offset xs) :=
    reads_slice s.memory source xs (NLARealMergePassSetup.middle xs.length width offset)
      (NLARealMergePassSetup.finish xs.length width offset-NLARealMergePassSetup.middle xs.length width offset) hRead
  have hm:=NLARealMergePassGeometry.middle_bounds xs.length width offset hOffset
  have hf:=NLARealMergePassGeometry.finish_bounds xs.length width offset hOffset
  have hs:=pair_separation source destination xs.length offset
    (NLARealMergePassSetup.middle xs.length width offset) (NLARealMergePassSetup.finish xs.length width offset) hm.1 hf.1 hf.2 hSeparate
  obtain ⟨ticks,result,heMerge,hFetch,hMemory,hWords,hOutside,hIndex,hReal,hTicks⟩:=
    merge_in_caller (header++argsCode) [.halt] (.indexAdd 114354 114363 114362 1)
      (leftWords width offset xs) (rightWords width offset xs)
      (source+3*offset) (source+3*NLARealMergePassSetup.middle xs.length width offset) (destination+3*offset) prepared
      (by simp [prepared,header_length,argsCode_length]) hPL hPR hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hRL hRR
      (by simpa only [hl,hr] using hs.1) (by simpa only [hl,hr] using hs.2)
  rw [←merge_embed] at heMerge hFetch
  have hZero : result.indices 114362=0 := by
    rw [hIndex 114362 (by omega)]
    simp [prepared,readyState]
  have hEnd : result.indices 114363=NLARealMergePassSetup.finish xs.length width offset := by
    rw [hIndex 114363 (by omega)]
    exact hv.2.2.2.2.2.2
  have heReturn : execute passProgram 1 result=some (returned result) := by
    simp only [execute,step,hFetch,Option.bind_some]
    rfl
  have heAll : execute passProgram (16+ticks+1) s=some (returned result) := by
    rw [show 16+ticks+1=16+(ticks+1) by omega,execute_add,heArgs,Option.bind_some,
      execute_add,heMerge,Option.bind_some]
    exact heReturn
  have hMem : (returned result).memory=
      writeRows s.memory (destination+3*offset) (pairWords width offset xs) := hMemory
  refine ⟨16+ticks+1,returned result,heAll,rfl,hMem,?_,?_,?_,?_,?_⟩
  · simp [returned,hEnd,hZero]
  · intro i hi
    have hNe : i≠114354:=by omega
    change Function.update result.indices 114354 (result.indices 114363+result.indices 114362) i=_
    rw [Function.update_of_ne hNe,hIndex i (by omega)]
    exact (ready_frames s).2.2 i (by omega)
  · intro i hi
    exact hReal i hi
  · rw [hMem]
    apply chunk_write_preserves_source s.memory source destination xs (pairWords width offset xs) offset
    · rw [pairWords_length width offset xs hOffset]
      omega
    · exact hRead
    · exact hSeparate
  · have hsLen:=NLARealMergePassGeometry.span_sum xs.length width offset hOffset
    rw [hl,hr] at hTicks
    omega

end NLAFastL1RecordMergePassChunk
end
