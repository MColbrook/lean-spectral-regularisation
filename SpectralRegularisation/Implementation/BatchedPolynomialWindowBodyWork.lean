module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowCellWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowAdvanceWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowInvariantWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowBody
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowState NLABatchedPolynomialWindowInvariant
open NLABatchedPolynomialWindowCell NLABatchedPolynomialWindowAdvance

theorem invariant_pc (L : Layout) (initial : MachineState) (done pc : ℕ) (s : MachineState)
    (h : Invariant L initial done s) : Invariant L initial done {s with pc:=pc} := by
  exact ⟨cached_transfer L done (done/L.outCols) (done%L.outCols) s _ h.cached (fun _ _ => rfl),
    h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem body_execute (L : Layout) (initial s : MachineState) (done : ℕ)
    (hDone : done < L.outRows*L.outCols) (hpc : s.pc=address 2)
    (hInv : Invariant L initial done s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hShift : L.shift+L.sourceCount ≤ L.outCount) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ ticks ≤ 8*L.outCount+12*L.sourceCount+39 ∧
      panelProgram[t.pc]?=some (.indexAdd 12711 12711 12720 (address 1)) ∧
      t.indices 12711=done ∧ t.indices 12726=L.outRows*L.outCols ∧ t.indices 12720=1 ∧
      Invariant L initial (done+1) (countedLoopBump t 12711 12720 (address 1)) := by
  obtain ⟨tc,cell,hec,hpcell,htc,hcc,hWords,hCellMem,hCellIdx,hCellReal⟩ :=
    cell_execute L done (done/L.outCols) (done%L.outCols) s hpc hInv.cached hBefore hShift
  obtain ⟨ta,t,wrapped,hea,hpt,hta,hChoice,hCounter,hCached,hAdvanceMem,hAdvanceReal,hAdvanceIdx,_⟩ :=
    advance_execute L done (done/L.outCols) (done%L.outCols) cell hpcell hcc
  have hExec : execute panelProgram (tc+ta) s=some t := by
    rw [execute_add,hec,Option.bind_some]
    exact hea
  have hCols : 0 < L.outCols := by
    by_contra h
    have hz : L.outCols=0 := by omega
    simp only [hz,Nat.mul_zero] at hDone
    omega
  have hNext := ghost_next_indices L.outCols done hCols wrapped hChoice
  have hCacheFinal : Cached L (done+1) ((done+1)/L.outCols) ((done+1)%L.outCols)
      (countedLoopBump t 12711 12720 (address 1)) := by
    rw [hNext.1,hNext.2]
    exact hCached
  have hCompleted : Completed L cell.memory initial.memory (done+1) := by
    apply completed_next L initial.memory s.memory cell.memory done hInv.completed
    · intro z hz
      exact (hWords z hz).trans (expectedWord_initial L initial s done _ _ z hInv hBefore)
    · exact hCellMem
  have hCellEnd : outputCursor L done+2*L.outCount ≤ L.output+2*L.outCount*(L.outRows*L.outCols) := by
    have hm := Nat.mul_le_mul_left (2*L.outCount) (show done+1 ≤ L.outRows*L.outCols by omega)
    dsimp only [outputCursor]
    nlinarith
  have hLimit : t.indices 12726=L.outRows*L.outCols := by
    simpa [countedLoopBump] using hCached.params.entries
  have hOne : t.indices 12720=1 := by simpa [countedLoopBump] using hCached.params.one
  refine ⟨tc+ta,t,hExec,by omega,?_,hCounter,hLimit,hOne,hCacheFinal,?_,?_,?_,?_⟩
  · rw [hpt]
    exact bump_instruction
  · change Completed L t.memory initial.memory (done+1)
    rw [hAdvanceMem]
    exact hCompleted
  · intro z hz
    change t.memory z=initial.memory z
    rw [hAdvanceMem]
    have hOutside : z < outputCursor L done ∨ outputCursor L done+2*L.outCount ≤ z := by
      have hStart : L.output ≤ outputCursor L done := by
        dsimp only [outputCursor]
        omega
      rcases hz with hz|hz
      · left;omega
      · right;omega
    exact (hCellMem z hOutside).trans (hInv.memoryFrame z hz)
  · intro i hi
    change (Function.update t.indices 12711 (t.indices 12711+t.indices 12720)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠12711)]
    exact (hAdvanceIdx i hi).trans ((hCellIdx i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hAdvanceReal i).trans ((hCellReal i hi).trans (hInv.realFrame i hi))

end NLABatchedPolynomialWindowBody
