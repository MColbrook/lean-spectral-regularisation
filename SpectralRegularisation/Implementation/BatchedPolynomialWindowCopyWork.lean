module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowControlWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowStateWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowReadyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowControl NLABatchedPolynomialWindowState
open NLABatchedPolynomialWindowReady NLABatchedPolynomialWindowFrames

theorem copy_execute (clipped : Bool) (L : Layout) (done row col q : ℕ) (s : MachineState)
    (hpc : s.pc=address (if clipped then 8 else 9)) (hc : Cached L done row col s)
    (hq : (if clipped then s.indices 12732 else L.sourceCount)=q)
    (hBefore : sourceCursor L row col+2*q ≤ outputCursor L done+2*L.shift) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 11 ∧
      ticks ≤ 12*q+11 ∧ Cached L done row col t ∧
      (∀ z < 2*q, t.memory (outputCursor L done+2*L.shift+z)=s.memory (sourceCursor L row col+z)) ∧
      (∀ z, z < outputCursor L done+2*L.shift ∨ outputCursor L done+2*L.shift+2*q ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let args := copyAssignments clipped
  let b := if clipped then 8 else 9
  let u := run args {s with pc:=0}
  let ready := callResult b 10 u
  have hBlock : block b=call b 10 (NLANaturalIndexCode.program args) := by cases clipped <;> rfl
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  have hSetup := execute_call b 10 (NLANaturalIndexCode.program args)
    (by cases clipped <;> decide) hBlock s u hpc args.length he hh
  have hReady : ready.indices 0=2*q ∧ ready.indices 15=sourceCursor L row col ∧
      ready.indices 16=outputCursor L done+2*L.shift := by
    change (run (copyAssignments clipped) {s with pc:=0}).indices 0=2*q ∧
      (run (copyAssignments clipped) {s with pc:=0}).indices 15=sourceCursor L row col ∧
      (run (copyAssignments clipped) {s with pc:=0}).indices 16=outputCursor L done+2*L.shift
    simpa only [hq] using copy_ready clipped L done row col s hc
  have hMemory : ready.memory=s.memory := run_memory args {s with pc:=0}
  have hHigh (i : ℕ) (hi : 12700 ≤ i) : ready.indices i=s.indices i := by
    change (run args {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    cases clipped <;> simp [args,copyAssignments] at ha
    all_goals rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨tc,v,hec,hhc,hWords,hMem,hCount,hIdx,htc⟩ := copyWordsProgram_correct
    (2*q) (sourceCursor L row col) (outputCursor L done+2*L.shift)
    {ready with pc:=0} rfl hReady.1 hReady.2.1 hReady.2.2 (Or.inr hBefore)
  have hCall := execute_call 10 11 copyWordsProgram (by decide) rfl ready v rfl tc hec hhc
  have hExec : execute panelProgram (args.length+1+(tc+1)) s=some (callResult 10 11 v) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨args.length+1+(tc+1),callResult 10 11 v,hExec,rfl,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · have hn : args.length=3 := by cases clipped <;> rfl
    omega
  · apply cached_transfer L done row col s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hHigh i hi)
  · intro z hz
    exact (hWords z hz).trans (congrFun hMemory _)
  · intro z hz
    exact (hMem z hz).trans (congrFun hMemory z)

end NLABatchedPolynomialWindowCopy
