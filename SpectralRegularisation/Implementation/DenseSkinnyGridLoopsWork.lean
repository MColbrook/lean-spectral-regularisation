module

public import SpectralRegularisation.Implementation.DenseSkinnyGridInvariantWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyGridLoops
open DeterministicSpectralRegularisation NLADenseSkinnyProgram NLADenseSkinnySetup
open NLADenseSkinnyInitialization NLADenseSkinnyControl NLADenseSkinnyGridInvariant
open NLAThinProductBlocking

def iterationClock (q R w : ℕ) : ℕ := NLAThinTileInputs.tileClock q R w+32*(w*w+1)+18

theorem counter_update_invariant {q R n w a b out row column : ℕ} {initial s : MachineState}
    (h : GridInvariant q R n w a b out row column initial s) (j value pc : ℕ) (hj : j = 1613 ∨ j = 1614) :
    GridInvariant q R n w a b out row column initial
      {s with pc := pc,indices := Function.update s.indices j value} := by
  apply h.transfer
  · apply cache_transfer h.toCaches
    intro i hi
    have hApart : i ≠ j := by rcases hj with rfl|rfl <;> simp_all [cacheIndices] <;> omega
    simp [hApart]
  · rfl

theorem completed_row_invariant {q R n w a b out row : ℕ} {initial s : MachineState}
    (h : GridInvariant q R n w a b out row (blockCount n w) initial s) :
    GridInvariant q R n w a b out (row+1) 0 initial s := by
  refine ⟨h.toCaches,?_,h.memory⟩
  intro u hu
  rw [h.blocks u hu]
  by_cases hLess : u < row+1
  · by_cases hOld : u < row
    · simp [hLess,hOld]
    · have hEq : u = row := by omega
      subst u
      simp
  · have hOld : ¬u < row := by omega
    have hEq : u ≠ row := by omega
    simp [hLess,hOld,hEq,NLADenseSkinnyBlockSum.cumulative_zero]

theorem column_loop {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out row column remaining : ℕ) (initial s : MachineState)
    (hpc : s.pc = address scheme 5) (h : GridInvariant q R n w a b out row column initial s)
    (hRow : s.indices 1613 = row) (hColumn : s.indices 1614 = column)
    (hR : row < blockCount n w) (hRemaining : column+remaining = blockCount n w) :
    ∃ ticks final, execute (denseSkinnyProgram scheme) ticks s = some final ∧ final.pc = address scheme 9 ∧
      ticks ≤ remaining*iterationClock q R w+1 ∧
      GridInvariant q R n w a b out row (blockCount n w) initial final ∧
      final.indices 1613 = row ∧ final.indices 1614 = blockCount n w ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction remaining generalizing column s with
  | zero =>
      have hColumnEq : column = blockCount n w := by omega
      have hNot : ¬s.indices 1614 < s.indices 1611 := by rw [hColumn,h.count];omega
      let final : MachineState := {s with pc := address scheme 9}
      have he := column_guard_execute scheme s hpc
      rw [ite_eq_right hNot] at he
      rw [hColumnEq] at h
      refine ⟨1,final,he,rfl,by simp,h.transfer (cache_with_pc h.toCaches _) rfl,
        hRow,hColumn.trans hColumnEq,?_,?_⟩
      · intro i hi;rfl
      · intro i hi;rfl
  | succ remaining ih =>
      have hC : column < blockCount n w := by omega
      have hLess : s.indices 1614 < s.indices 1611 := by rw [hColumn,h.count];exact hC
      have heGuard := column_guard_execute scheme s hpc
      rw [ite_eq_left hLess] at heGuard
      let entered : MachineState := {s with pc := address scheme 6}
      have hEntered : GridInvariant q R n w a b out row column initial entered :=
        h.transfer (cache_with_pc h.toCaches _) rfl
      obtain ⟨tBody,body,heBody,hpBody,htBody,hBody,hBodyRow,hBodyColumn,hiBody,hrBody⟩ :=
        tile_scatter_step scheme hq n w a b out row column initial entered rfl hEntered hRow hColumn hR hC
      have heAdvance := advance_column_execute scheme body hpBody hBody.one
      let next := advanceColumn scheme body
      have hNext : GridInvariant q R n w a b out row (column+1) initial next := by
        exact counter_update_invariant hBody 1614 (body.indices 1614+1) (address scheme 5) (Or.inr rfl)
      have hNextRow : next.indices 1613 = row := by simp [next,advanceColumn,hBodyRow]
      have hNextColumn : next.indices 1614 = column+1 := by simp [next,advanceColumn,hBodyColumn]
      obtain ⟨tTail,final,heTail,hp,htTail,hFinal,hFinalRow,hFinalColumn,hiTail,hrTail⟩ :=
        ih (column+1) next rfl hNext hNextRow hNextColumn (by omega)
      refine ⟨1+(tBody+(2+tTail)),final,?_,hp,?_,hFinal,hFinalRow,hFinalColumn,?_,?_⟩
      · rw [execute_add,heGuard,Option.bind_some,execute_add,heBody,Option.bind_some,
          execute_add,heAdvance,Option.bind_some]
        exact heTail
      · dsimp only [iterationClock] at htTail ⊢
        nlinarith only [htBody,htTail]
      · intro i hi
        exact (hiTail i hi).trans ((by simp [next,advanceColumn,show i ≠ 1614 by omega] : next.indices i = body.indices i).trans
          (hiBody i hi))
      · intro i hi
        exact (hrTail i hi).trans (hrBody i hi)

theorem row_loop {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b out row remaining : ℕ) (initial s : MachineState)
    (hpc : s.pc = address scheme 3) (h : GridInvariant q R n w a b out row 0 initial s)
    (hRow : s.indices 1613 = row) (hRemaining : row+remaining = blockCount n w) :
    ∃ ticks final, execute (denseSkinnyProgram scheme) ticks s = some final ∧ final.pc = address scheme 10 ∧
      ticks ≤ remaining*(blockCount n w*iterationClock q R w+6)+1 ∧
      GridInvariant q R n w a b out (blockCount n w) 0 initial final ∧
      final.indices 1613 = blockCount n w ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction remaining generalizing row s with
  | zero =>
      have hRowEq : row = blockCount n w := by omega
      have hNot : ¬s.indices 1613 < s.indices 1611 := by rw [hRow,h.count];omega
      let final : MachineState := {s with pc := address scheme 10}
      have he := row_guard_execute scheme s hpc
      rw [ite_eq_right hNot] at he
      rw [hRowEq] at h
      refine ⟨1,final,he,rfl,by simp,h.transfer (cache_with_pc h.toCaches _) rfl,hRow.trans hRowEq,?_,?_⟩
      · intro i hi;rfl
      · intro i hi;rfl
  | succ remaining ih =>
      have hR : row < blockCount n w := by omega
      have hLess : s.indices 1613 < s.indices 1611 := by rw [hRow,h.count];exact hR
      have heGuard := row_guard_execute scheme s hpc
      rw [ite_eq_left hLess] at heGuard
      let entered : MachineState := {s with pc := address scheme 4}
      have heReset := reset_column_execute scheme entered rfl
      let reset := resetColumn scheme entered
      have hReset : GridInvariant q R n w a b out row 0 initial reset := by
        have hEntered := h.transfer (cache_with_pc h.toCaches (address scheme 4)) rfl
        exact counter_update_invariant hEntered 1614 0 (address scheme 5) (Or.inr rfl)
      have hResetRow : reset.indices 1613 = row := by simp [reset,resetColumn,entered,hRow]
      have hResetColumn : reset.indices 1614 = 0 := by simp [reset,resetColumn]
      obtain ⟨tColumns,columns,heColumns,hpColumns,htColumns,hColumns,hColumnsRow,hColumnsColumn,hiColumns,hrColumns⟩ :=
        column_loop scheme hq n w a b out row 0 (blockCount n w) initial reset rfl hReset hResetRow hResetColumn hR (by omega)
      have heAdvance := advance_row_execute scheme columns hpColumns hColumns.one
      let next := advanceRow scheme columns
      have hNext : GridInvariant q R n w a b out (row+1) 0 initial next :=
        counter_update_invariant (completed_row_invariant hColumns) 1613 (columns.indices 1613+1) (address scheme 3) (Or.inl rfl)
      have hNextRow : next.indices 1613 = row+1 := by simp [next,advanceRow,hColumnsRow]
      obtain ⟨tTail,final,heTail,hp,htTail,hFinal,hFinalRow,hiTail,hrTail⟩ :=
        ih (row+1) next rfl hNext hNextRow (by omega)
      refine ⟨1+(2+(tColumns+(2+tTail))),final,?_,hp,?_,hFinal,hFinalRow,?_,?_⟩
      · rw [execute_add,heGuard,Option.bind_some,execute_add,heReset,Option.bind_some,
          execute_add,heColumns,Option.bind_some,execute_add,heAdvance,Option.bind_some]
        exact heTail
      · nlinarith only [htColumns,htTail]
      · intro i hi
        have hAdvance : next.indices i = columns.indices i := by simp [next,advanceRow,show i ≠ 1613 by omega]
        have hResetIndex : reset.indices i = s.indices i := by simp [reset,resetColumn,entered,show i ≠ 1614 by omega]
        exact (hiTail i hi).trans (hAdvance.trans ((hiColumns i hi).trans hResetIndex))
      · intro i hi
        exact (hrTail i hi).trans (hrColumns i hi)

end NLADenseSkinnyGridLoops

