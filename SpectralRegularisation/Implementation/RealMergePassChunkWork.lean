module

public import SpectralRegularisation.Implementation.RealMergePassGeometryWork
public import SpectralRegularisation.Implementation.RealMergePassProgramWork

@[expose] public section

/-! Ordinary stored-array semantics and charged return for a single
iteration of the fixed merge pass. The actual clipped endpoints and list
contents are derived from the full source array. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassChunk
open DeterministicSpectralRegularisation NLARealMergeMemory NLARealMergePassSetup
  NLARealMergePassGeometry NLARealMergePassProgram NLARealMergeRoot

def leftWords (width offset : ℕ) (xs : List ℝ) : List ℝ :=
  (xs.drop offset).take (middle xs.length width offset-offset)
def rightWords (width offset : ℕ) (xs : List ℝ) : List ℝ :=
  (xs.drop (middle xs.length width offset)).take
    (finish xs.length width offset-middle xs.length width offset)
def pairWords (width offset : ℕ) (xs : List ℝ) : List ℝ :=
  List.merge (leftWords width offset xs) (rightWords width offset xs)
    (fun u v => decide (u≤v))

theorem pairWords_length (width offset : ℕ) (xs : List ℝ) (h : offset ≤ xs.length) :
    (pairWords width offset xs).length=finish xs.length width offset-offset := by
  simp only [pairWords,List.length_merge,leftWords,rightWords,
    left_slice_length xs width offset h,right_slice_length xs width offset h]
  exact span_sum xs.length width offset h

def returned (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 5004 (s.indices 5013+s.indices 5012)}

theorem chunk_correct (width source destination offset : ℕ) (xs : List ℝ)
    (s : MachineState) (hpc : s.pc=2) (hOffset : offset ≤ xs.length)
    (hN : s.indices 5000=xs.length) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hOff : s.indices 5004=offset) (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute passProgram ticks s=some final ∧ final.pc=1 ∧
      final.memory=writeList s.memory (destination+offset) (pairWords width offset xs) ∧
      final.indices 5004=finish xs.length width offset ∧
      (∀ i, (20 ≤ i ∧ i < 5010 ∧ i≠5004) ∨ 5014 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧
      Reads final.memory source xs ∧
      ticks ≤ 11*(finish xs.length width offset-offset)+24 := by
  let prepared : MachineState:={readyState s with pc:=17}
  have heArgs : execute passProgram 13 s=some prepared:=args_in_pass s hpc
  have hv:=ready_values xs.length width source destination offset s hN hW hSource hDestination hOff
  have hl : (leftWords width offset xs).length=middle xs.length width offset-offset :=
    left_slice_length xs width offset hOffset
  have hr : (rightWords width offset xs).length=finish xs.length width offset-middle xs.length width offset :=
    right_slice_length xs width offset hOffset
  have hPL : prepared.indices 0=(leftWords width offset xs).length := hv.1.trans hl.symm
  have hPR : prepared.indices 1=(rightWords width offset xs).length := hv.2.1.trans hr.symm
  have hRL : Reads prepared.memory (source+offset) (leftWords width offset xs) :=
    reads_slice s.memory source xs offset (middle xs.length width offset-offset) hRead
  have hRR : Reads prepared.memory (source+middle xs.length width offset) (rightWords width offset xs) :=
    reads_slice s.memory source xs (middle xs.length width offset)
      (finish xs.length width offset-middle xs.length width offset) hRead
  have hm:=middle_bounds xs.length width offset hOffset
  have hf:=finish_bounds xs.length width offset hOffset
  have hs:=pair_separation source destination xs.length offset
    (middle xs.length width offset) (finish xs.length width offset) hm.1 hf.1 hf.2 hSeparate
  obtain ⟨ticks,result,heMerge,hFetch,hMemory,hWords,hOutside,hNL,hNR,hIndex,hReal,hTicks⟩:=
    merge_in_caller (header++argsCode) [.halt] (.indexAdd 5004 5013 5012 1)
      (leftWords width offset xs) (rightWords width offset xs)
      (source+offset) (source+middle xs.length width offset) (destination+offset) prepared
      (by simp [prepared,header_length,argsCode_length]) hPL hPR hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hRL hRR
      (by simpa only [hl,hr] using hs.1) (by simpa only [hl,hr] using hs.2)
  rw [←merge_embed] at heMerge hFetch
  have hZero : result.indices 5012=0 := by
    rw [hIndex 5012 (by omega)]
    simp [prepared,readyState]
  have hEnd : result.indices 5013=finish xs.length width offset := by
    rw [hIndex 5013 (by omega)]
    exact hv.2.2.2.2.2.2
  have heReturn : execute passProgram 1 result=some (returned result) := by
    simp only [execute,step,hFetch,Option.bind_some]
    rfl
  have heAll : execute passProgram (13+ticks+1) s=some (returned result) := by
    rw [show 13+ticks+1=13+(ticks+1) by omega,execute_add,heArgs,Option.bind_some,
      execute_add,heMerge,Option.bind_some]
    exact heReturn
  have hMem : (returned result).memory=
      writeList s.memory (destination+offset) (pairWords width offset xs) := hMemory
  refine ⟨13+ticks+1,returned result,heAll,rfl,hMem,?_,?_,?_,?_,?_⟩
  · simp [returned,hEnd,hZero]
  · intro i hi
    have hNe : i≠5004:=by omega
    change Function.update result.indices 5004 (result.indices 5013+result.indices 5012) i=_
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
  · have hsLen:=span_sum xs.length width offset hOffset
    rw [hl,hr] at hTicks
    omega

end NLARealMergePassChunk
end
