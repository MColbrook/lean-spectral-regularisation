module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBranchWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowCopyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowSelection
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowControl NLABatchedPolynomialWindowState
open NLABatchedPolynomialWindowReady NLABatchedPolynomialWindowFrames
open NLABatchedPolynomialWindowBranch NLABatchedPolynomialWindowCopy

theorem availability_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 6) (hc : Cached L done row col s) :
    ∃ t, execute panelProgram 3 s=some t ∧ t.pc=address 7 ∧ Cached L done row col t ∧
      t.indices 12732=L.rowCap-(L.rowStart+row)*L.rowStride ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
  have hKeeps : ∀ a∈availabilityAssignments, ¬paramSlot (destination a) := by
    intro a ha
    simp only [availabilityAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [destination,paramSlot]
  obtain ⟨t,he,hpt,hparams,hm,hr,hindices⟩ := settings_execute availabilityAssignments 6 7
    (by decide) rfl hKeeps L s hpc hc.params
  have hPointers : Pointers L done row col t := by
    apply pointers_transfer L done row col s t hc.pointers
    intro i hlo hhi
    rw [hindices]
    apply run_index_outside
    intro a ha
    simp only [availabilityAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega
  refine ⟨t,he,hpt,⟨hparams,hPointers⟩,?_,hm,hr⟩
  rw [hindices]
  exact availability_ready L done row col s hc

theorem selected_copy_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 7) (hc : Cached L done row col s)
    (hAvailable : s.indices 12732=L.rowCap-(L.rowStart+row)*L.rowStride)
    (hBefore : sourceCursor L row col+2*available L row ≤ outputCursor L done+2*L.shift) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 11 ∧
      ticks ≤ 12*available L row+12 ∧ Cached L done row col t ∧
      (∀ z < 2*available L row,
        t.memory (outputCursor L done+2*L.shift+z)=s.memory (sourceCursor L row col+z)) ∧
      (∀ z, z < outputCursor L done+2*L.shift ∨ outputCursor L done+2*L.shift+2*available L row ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hChoice : ∃ clipped : Bool,
      (if clipped then s.indices 12732 else L.sourceCount)=available L row ∧
      execute panelProgram 1 s=some {s with pc:=address (if clipped then 8 else 9)} := by
    by_cases h : L.rowCap-(L.rowStart+row)*L.rowStride < L.sourceCount
    · refine ⟨true,?_,?_⟩
      · simp only [Bool.true_eq,ite_true,hAvailable,available]
        exact (Nat.min_eq_right (Nat.le_of_lt h)).symm
      · have hCmp : s.indices 12732 < s.indices 12703 := by rw [hAvailable,hc.params.sourceCount];exact h
        simpa only [hCmp,ite_true,Bool.true_eq] using
          branch_execute 7 12732 12703 8 9 (by decide) rfl s hpc
    · refine ⟨false,?_,?_⟩
      · simp only [Bool.false_eq_true,ite_false,available]
        exact (Nat.min_eq_left (by omega)).symm
      · have hCmp : ¬s.indices 12732 < s.indices 12703 := by rw [hAvailable,hc.params.sourceCount];exact h
        simpa only [hCmp,ite_false,Bool.false_eq_true] using
          branch_execute 7 12732 12703 8 9 (by decide) rfl s hpc
  obtain ⟨clipped,hq,hBranch⟩ := hChoice
  let u : MachineState := {s with pc:=address (if clipped then 8 else 9)}
  have hcU : Cached L done row col u := cached_transfer L done row col s u hc (fun _ _ => rfl)
  obtain ⟨ticks,t,he,hpt,ht,hct,hWords,hMem,hIdx,hReal⟩ :=
    copy_execute clipped L done row col (available L row) u rfl hcU hq hBefore
  have hExec : execute panelProgram (1+ticks) s=some t := by
    rw [execute_add,hBranch,Option.bind_some]
    exact he
  exact ⟨1+ticks,t,hExec,hpt,by omega,hct,hWords,hMem,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩

theorem prepared_copy_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 6) (hc : Cached L done row col s)
    (hBefore : sourceCursor L row col+2*available L row ≤ outputCursor L done+2*L.shift) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 11 ∧
      ticks ≤ 12*L.sourceCount+15 ∧ Cached L done row col t ∧
      (∀ z < 2*available L row,
        t.memory (outputCursor L done+2*L.shift+z)=s.memory (sourceCursor L row col+z)) ∧
      (∀ z, z < outputCursor L done+2*L.shift ∨ outputCursor L done+2*L.shift+2*available L row ≤ z →
        t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨u,he,hpu,hcu,ha,hm,hr⟩ := availability_execute L done row col s hpc hc
  obtain ⟨ticks,t,het,hpt,ht,hct,hw,hmem,hi,hreals⟩ :=
    selected_copy_execute L done row col u hpu hcu ha hBefore
  have hExec : execute panelProgram (3+ticks) s=some t := by
    rw [execute_add,he,Option.bind_some]
    exact het
  refine ⟨3+ticks,t,hExec,hpt,?_,hct,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · have hq : available L row ≤ L.sourceCount := Nat.min_le_left _ _
    omega
  · intro z hz
    exact (hw z hz).trans (congrFun hm _)
  · intro z hz
    exact (hmem z hz).trans (congrFun hm z)

end NLABatchedPolynomialWindowSelection
