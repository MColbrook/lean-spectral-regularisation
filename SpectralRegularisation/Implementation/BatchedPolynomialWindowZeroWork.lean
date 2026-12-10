module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowControlWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowStateWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowReadyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowZero
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowControl NLABatchedPolynomialWindowState
open NLABatchedPolynomialWindowReady NLABatchedPolynomialWindowFrames

theorem zero_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 2) (hc : Cached L done row col s) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 4 ∧
      ticks ≤ 8*L.outCount+9 ∧ Cached L done row col t ∧
      (∀ z < 2*L.outCount, t.memory (outputCursor L done+z)=0) ∧
      (∀ z, z < outputCursor L done ∨ outputCursor L done+2*L.outCount ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run zeroAssignments {s with pc:=0}
  let ready := callResult 2 3 u
  obtain ⟨he,hh,hp⟩ := program_correct zeroAssignments {s with pc:=0} rfl
  have hSetup := execute_call 2 3 (NLANaturalIndexCode.program zeroAssignments)
    (by decide) rfl s u hpc zeroAssignments.length he hh
  have hReady : ready.indices 0=2*L.outCount ∧ ready.indices 16=outputCursor L done :=
    zero_ready L done row col s hc
  have hMemory : ready.memory=s.memory := run_memory zeroAssignments {s with pc:=0}
  have hHigh (i : ℕ) (hi : 12700 ≤ i) : ready.indices i=s.indices i := by
    change (run zeroAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [zeroAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨tz,v,hz,hhz,hpz,htz,hWords,hMem,hCount,hEnd,hIdx,hReal⟩ :=
    NLAMemoryZero.zeroProgram_correct (2*L.outCount) (outputCursor L done)
      {ready with pc:=0} rfl hReady.1 hReady.2
  have hCall := execute_call 3 4 NLAMemoryZero.zeroProgram (by decide) rfl ready v rfl tz hz hhz
  have hExec : execute panelProgram (zeroAssignments.length+1+(tz+1)) s=
      some (callResult 3 4 v) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨zeroAssignments.length+1+(tz+1),callResult 3 4 v,hExec,rfl,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · simp only [zeroAssignments,List.length_cons,List.length_nil] at *
    omega
  · apply cached_transfer L done row col s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hHigh i hi)
  · exact hWords
  · intro z hz
    exact (hMem z hz).trans (congrFun hMemory z)

end NLABatchedPolynomialWindowZero
