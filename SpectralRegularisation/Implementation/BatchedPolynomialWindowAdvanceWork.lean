module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowAdvanceDataWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBranchWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowReadyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowControl NLABatchedPolynomialWindowFrames
open NLABatchedPolynomialWindowBranch NLABatchedPolynomialWindowAdvanceData

theorem advance_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 11) (hc : Cached L done row col s) :
    ∃ (ticks : ℕ) (t : MachineState) (wrapped : Bool), execute panelProgram ticks s=some t ∧ t.pc=address 14 ∧ ticks ≤ 13 ∧
      (wrapped=true ↔ L.outCols ≤ col+1) ∧ t.indices 12711=done ∧
      Cached L (done+1) (if wrapped then row+1 else row) (if wrapped then 0 else col+1)
        (countedLoopBump t 12711 12720 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hKeeps : ∀ a∈advanceAssignments, ¬paramSlot (destination a) := by
    simp [advanceAssignments,destination,paramSlot]
  obtain ⟨u,hea,hpu,hparams,hm,hr,hindices⟩ := settings_execute advanceAssignments 11 12
    (by decide) rfl hKeeps L s hpc hc.params
  have hAdv : execute panelProgram 5 s=some u := by simpa [advanceAssignments] using hea
  have hUTrace : u.indices=(run advanceAssignments s).indices :=
    hindices.trans (run_indices_congr advanceAssignments {s with pc:=0} s rfl)
  have hCol : u.indices 12713=col+1 := by
    rw [hindices]
    exact (NLABatchedPolynomialWindowReady.advance_ready L done row col s hc).1
  have hRun : ∃ (ticks : ℕ) (t : MachineState) (wrapped : Bool),
      execute panelProgram ticks s=some t ∧ t.pc=address 14 ∧ ticks ≤ 13 ∧
      (wrapped=true ↔ L.outCols ≤ col+1) ∧
      t.indices=(run (afterAssignments wrapped) s).indices ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
    by_cases h : col+1 < L.outCols
    · have hCmp : u.indices 12713 < u.indices 12735 := by rw [hCol,hparams.outCols];exact h
      have hBranch : execute panelProgram 1 u=some {u with pc:=address 14} := by
        simpa only [hCmp,ite_true] using branch_execute 12 12713 12735 14 13 (by decide) rfl u hpu
      have he : execute panelProgram (5+1) s=some {u with pc:=address 14} := by
        rw [execute_add,hAdv,Option.bind_some]
        exact hBranch
      refine ⟨6,{u with pc:=address 14},false,he,rfl,by omega,?_,?_,hm,hr⟩
      · simp only [Bool.false_eq_true,false_iff]
        omega
      · simpa only [afterAssignments,Bool.false_eq_true,ite_false,List.append_nil] using hUTrace
    · have hCmp : ¬u.indices 12713 < u.indices 12735 := by rw [hCol,hparams.outCols];exact h
      let v : MachineState := {u with pc:=address 13}
      have hBranch : execute panelProgram 1 u=some v := by
        simpa only [hCmp,ite_false] using branch_execute 12 12713 12735 14 13 (by decide) rfl u hpu
      have hKeepsWrap : ∀ a∈wrapAssignments, ¬paramSlot (destination a) := by
        simp [wrapAssignments,destination,paramSlot]
      have hpV : Params L v := params_transfer L u v hparams (fun _ _ => rfl)
      obtain ⟨t,hew,hpt,hptParams,hwm,hwr,hwindices⟩ := settings_execute wrapAssignments 13 14
        (by decide) rfl hKeepsWrap L v rfl hpV
      have hWrap : execute panelProgram 7 v=some t := by simpa [wrapAssignments] using hew
      have he : execute panelProgram ((5+1)+7) s=some t := by
        rw [execute_add,execute_add,hAdv,Option.bind_some,hBranch,Option.bind_some]
        exact hWrap
      refine ⟨13,t,true,he,hpt,by omega,?_,?_,hwm.trans hm,hwr.trans hr⟩
      · simp only [Bool.true_eq,true_iff]
        omega
      · rw [hwindices]
        have hh := run_indices_congr wrapAssignments {v with pc:=0} (run advanceAssignments s) hUTrace
        simpa only [afterAssignments,Bool.true_eq,ite_true,run_append] using hh
  obtain ⟨ticks,t,wrapped,he,hpt,ht,hChoice,hTrace,hMemory,hReal⟩ := hRun
  have hCounter : t.indices 12711=done := by
    rw [hTrace]
    have hk : ∀ a∈afterAssignments wrapped, (12711:ℕ)≠destination a := by
      cases wrapped <;> simp [afterAssignments,advanceAssignments,wrapAssignments,destination]
    exact (run_index_outside (afterAssignments wrapped) s 12711 hk).trans hc.pointers.counter
  have hBump : (countedLoopBump t 12711 12720 (address 1)).indices=(afterState wrapped s).indices := by
    change Function.update t.indices 12711 (t.indices 12711+t.indices 12720)=_
    rw [hTrace]
    rfl
  have hCached := NLABatchedPolynomialWindowState.cached_transfer L (done+1)
    (if wrapped then row+1 else row) (if wrapped then 0 else col+1)
    (afterState wrapped s) (countedLoopBump t 12711 12720 (address 1))
    (after_cached wrapped L done row col s hc) (fun i _ => congrFun hBump i)
  exact ⟨ticks,t,wrapped,he,hpt,ht,hChoice,hCounter,hCached,hMemory,hReal,
    (execute_frames _ s _ he).1,(execute_frames _ s _ he).2⟩

end NLABatchedPolynomialWindowAdvance
