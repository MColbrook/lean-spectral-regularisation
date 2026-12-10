module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBranchWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowStateWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowBounds
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowBranch NLABatchedPolynomialWindowState

theorem bounds_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 4) (hc : Cached L done row col s) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ ticks ≤ 2 ∧
      t.pc=(if L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols then address 6 else address 11) ∧
      Cached L done row col t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧ t.indices=s.indices := by
  by_cases hRow : L.rowStart+row < L.sourceRows
  · have hCmpRow : s.indices 12714 < s.indices 12701 := by rw [hc.pointers.absoluteRow,hc.params.sourceRows];exact hRow
    let u : MachineState := {s with pc:=address 5}
    have hFirst : execute panelProgram 1 s=some u := by
      simpa only [hCmpRow,ite_true] using branch_execute 4 12714 12701 5 11 (by decide) rfl s hpc
    have hcU : Cached L done row col u := cached_transfer L done row col s u hc (fun _ _ => rfl)
    by_cases hCol : L.colStart+col < L.sourceCols
    · have hCmpCol : u.indices 12715 < u.indices 12702 := by rw [hcU.pointers.absoluteCol,hcU.params.sourceCols];exact hCol
      have hSecond := branch_execute 5 12715 12702 6 11 (by decide) rfl u rfl
      have he : execute panelProgram (1+1) s=some {s with pc:=address 6} := by
        rw [execute_add,hFirst,Option.bind_some]
        simpa only [hCmpCol,ite_true] using hSecond
      refine ⟨2,{s with pc:=address 6},he,by omega,?_,?_,rfl,rfl,rfl⟩
      · simp only [hRow,hCol,and_self,ite_true]
      · exact cached_transfer L done row col s _ hc (fun _ _ => rfl)
    · have hCmpCol : ¬u.indices 12715 < u.indices 12702 := by rw [hcU.pointers.absoluteCol,hcU.params.sourceCols];exact hCol
      have hSecond := branch_execute 5 12715 12702 6 11 (by decide) rfl u rfl
      have he : execute panelProgram (1+1) s=some {s with pc:=address 11} := by
        rw [execute_add,hFirst,Option.bind_some]
        simpa only [hCmpCol,ite_false] using hSecond
      refine ⟨2,{s with pc:=address 11},he,by omega,?_,?_,rfl,rfl,rfl⟩
      · simp only [hCol,and_false,ite_false]
      · exact cached_transfer L done row col s _ hc (fun _ _ => rfl)
  · have hCmpRow : ¬s.indices 12714 < s.indices 12701 := by rw [hc.pointers.absoluteRow,hc.params.sourceRows];exact hRow
    have he := branch_execute 4 12714 12701 5 11 (by decide) rfl s hpc
    refine ⟨1,{s with pc:=address 11},?_,by omega,?_,?_,rfl,rfl,rfl⟩
    · simpa only [hCmpRow,ite_false] using he
    · simp only [hRow,false_and,ite_false]
    · exact cached_transfer L done row col s _ hc (fun _ _ => rfl)

theorem source_prefix_before (L : Layout) (done row col : ℕ)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hRow : L.rowStart+row < L.sourceRows) (hCol : L.colStart+col < L.sourceCols) :
    sourceCursor L row col+2*available L row ≤ outputCursor L done := by
  have hr := Nat.mul_le_mul_right L.rowStride (Nat.le_of_lt hRow)
  have hc := Nat.mul_le_mul_right L.colStride (Nat.le_of_lt hCol)
  have hq : available L row ≤ L.sourceCount := Nat.min_le_left _ _
  dsimp only [sourceCursor,rowBase,outputCursor]
  nlinarith

end NLABatchedPolynomialWindowBounds
