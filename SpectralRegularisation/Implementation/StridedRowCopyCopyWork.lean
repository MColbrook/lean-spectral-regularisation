module

public import SpectralRegularisation.Implementation.StridedRowCopyControlWork

@[expose] public section

noncomputable section
namespace NLAStridedRowCopyCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAStridedRowCopyProgram NLAStridedRowCopyData NLAStridedRowCopyControl

theorem copy_execute (rows cols sourceStride destinationStride source output row : ℕ)
    (s : MachineState) (hr : row < rows) (hS : cols ≤ sourceStride) (hD : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source)
    (hpc : s.pc=address 2) (hc : Cached rows cols sourceStride destinationStride source output row s) :
    ∃ ticks t, execute rowCopyProgram ticks s=some t ∧ t.pc=address 4 ∧ ticks ≤ 12*cols+11 ∧
      Cached rows cols sourceStride destinationStride source output row t ∧
      (∀ z < 2*cols, t.memory (output+row*(2*destinationStride)+z)=s.memory (source+row*(2*sourceStride)+z)) ∧
      (∀ z, z < output+row*(2*destinationStride) ∨ output+row*(2*destinationStride)+2*cols ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 13300 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run copyAssignments {s with pc:=0}
  let ready := callResult 2 3 u
  obtain ⟨he,hh,hp⟩ := program_correct copyAssignments {s with pc:=0} rfl
  have hSetup := execute_call 2 3 (program copyAssignments) (by decide) rfl s u hpc copyAssignments.length he hh
  have hReady : ready.indices 0=2*cols ∧ ready.indices 15=source+row*(2*sourceStride) ∧
      ready.indices 16=output+row*(2*destinationStride) := copy_ready rows cols sourceStride destinationStride source output row s hc
  have hMemory : ready.memory=s.memory := run_memory copyAssignments {s with pc:=0}
  have hHigh (i : ℕ) (hi : 13200 ≤ i) : ready.indices i=s.indices i := by
    change (run copyAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  have hSourceEnd := row_end_le rows sourceStride cols row hr hS
  have hDestinationEnd := row_end_le rows destinationStride cols row hr hD
  have hRowSeparate : output+row*(2*destinationStride)+2*cols ≤ source+row*(2*sourceStride) ∨
      source+row*(2*sourceStride)+2*cols ≤ output+row*(2*destinationStride) := by
    rcases hSeparate with h|h
    · right;omega
    · left;omega
  obtain ⟨tc,v,hec,hhc,hWords,hMem,hCount,hIdx,htc⟩ := copyWordsProgram_correct
    (2*cols) (source+row*(2*sourceStride)) (output+row*(2*destinationStride))
    {ready with pc:=0} rfl hReady.1 hReady.2.1 hReady.2.2 hRowSeparate
  have hCall := execute_call 3 4 copyWordsProgram (by decide) rfl ready v rfl tc hec hhc
  have hExec : execute rowCopyProgram (copyAssignments.length+1+(tc+1)) s=some (callResult 3 4 v) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨copyAssignments.length+1+(tc+1),callResult 3 4 v,hExec,rfl,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · simp only [copyAssignments,List.length_cons,List.length_nil] at *
    omega
  · apply cached_transfer rows cols sourceStride destinationStride source output row s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hHigh i hi)
  · intro z hz
    exact (hWords z hz).trans (congrFun hMemory _)
  · intro z hz
    exact (hMem z hz).trans (congrFun hMemory z)

end NLAStridedRowCopyCopy
