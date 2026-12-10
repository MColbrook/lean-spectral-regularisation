module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine

theorem update_phase (initial s : MachineState) (hL : Layout initial) (h : CopyData initial s) :
    ∃ ticks f, execute NLARealWordAdd.addProgram ticks
        {run updateAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLARealWordAdd.addProgram f ∧ ticks ≤ 18*initial.indices 0+7 ∧ FinalData initial f := by
  let d := run updateAssignments {s with pc:=0}
  obtain ⟨h0,h15,h16,h17⟩ := update_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (workspaceEnd initial) :=
    (h.toCommonData.setup updateAssignments (by simp)).pc_transfer 0
  obtain ⟨ticks,f,he,hh,ht,hw,hm,hf⟩ :=
    addition_kernel (initial.indices 0) (initial.indices 16) (rowBase initial) (updatedBase initial)
      hL.update_separations.1 hL.update_separations.2 {d with pc:=0} rfl h0 h15 h16 h17
  refine ⟨ticks,f,he,hh,ht,?_⟩
  constructor
  · exact hd.after_kernel hf hm le_rfl ((intermediate_order initial).1.trans
        ((intermediate_order initial).2.1.trans
          ((intermediate_order initial).2.2.1.trans (intermediate_order initial).2.2.2.1))) (output_row_end initial hL.dimension)
  · intro col hc
    have hv := span_read {d with pc:=0} f (updatedBase initial) (initial.indices 0)
      (rowBase initial) (initial.indices 0) hm (Or.inl le_rfl) col hc
    change readComplex f.memory (rowBase initial) col=
      readComplex (run updateAssignments {s with pc:=0}).memory (rowBase initial) col at hv
    rw [run_memory] at hv
    exact hv.trans (h.row col hc)
  · intro row hr col hc
    have hFlat : initial.indices 0*row+col < initial.indices 0*initial.indices 0 := by
      simpa only [Nat.mul_comm] using flat_index_lt (initial.indices 0) row col hr hc
    by_cases hrow : row=0
    · subst row
      simp only [Nat.mul_zero,Nat.zero_add,if_true]
      rw [hw col hc]
      rw [hd.read_initial _ _ hL.sources_before_difference.1 col (by simpa using hFlat)]
      change _+readComplex (run updateAssignments {s with pc:=0}).memory (rowBase initial) col=_
      rw [run_memory,h.row col hc]
    · have hBelow : initial.indices 0 ≤ initial.indices 0*row+col := by
        have hrowPos : 1 ≤ row := by omega
        have hmul := Nat.mul_le_mul_left (initial.indices 0) hrowPos
        omega
      have hv := span_read {d with pc:=0} f (updatedBase initial) (initial.indices 0)
        (updatedBase initial+2*initial.indices 0)
        (initial.indices 0*initial.indices 0-initial.indices 0) hm (Or.inr le_rfl)
      have h0 : updatedBase initial+2*initial.indices 0 ≤
          updatedBase initial+2*(initial.indices 0*row+col) := by omega
      have h1 : updatedBase initial+2*initial.indices 0 ≤
          updatedBase initial+2*(initial.indices 0*row+col)+1 := by omega
      have hRead : readComplex f.memory (updatedBase initial) (initial.indices 0*row+col)=
          readComplex s.memory (updatedBase initial) (initial.indices 0*row+col) := by
        simp only [readComplex,hm _ (Or.inr h0),hm _ (Or.inr h1),d,run_memory]
      rw [hRead,h.copied _ hFlat,if_neg hrow,add_zero]

end NLARootSeedRowUpdateMachine
end
