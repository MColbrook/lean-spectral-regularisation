module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine

theorem copy_phase (initial s : MachineState) (hL : Layout initial) (h : RowData initial s) :
    ∃ ticks f, execute NLAComplexArrayCopy.copyProgram ticks
        {run copyAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLAComplexArrayCopy.copyProgram f ∧
      ticks ≤ 12*(initial.indices 0*initial.indices 0)+16 ∧ CopyData initial f := by
  let d := run copyAssignments {s with pc:=0}
  obtain ⟨h0,h15,h16⟩ := copy_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (updatedBase initial) :=
    (h.toCommonData.setup copyAssignments (by simp)).pc_transfer 0
  obtain ⟨ticks,f,he,hh,ht,hw,hm,hf⟩ :=
    copy_kernel (initial.indices 0*initial.indices 0) (initial.indices 16) (updatedBase initial)
      (Or.inr hL.copy_separation) {d with pc:=0} rfl h0 h15 h16
  refine ⟨ticks,f,he,hh,ht,?_⟩
  constructor
  · exact hd.after_kernel hf hm (intermediate_order initial).2.2.2.2
      ((intermediate_order initial).1.trans
        ((intermediate_order initial).2.1.trans
          ((intermediate_order initial).2.2.1.trans (intermediate_order initial).2.2.2.1))) le_rfl
  · intro col hc
    have hv := span_read {d with pc:=0} f (updatedBase initial)
      (initial.indices 0*initial.indices 0) (rowBase initial) (initial.indices 0)
      hm (Or.inl le_rfl) col hc
    change readComplex f.memory (rowBase initial) col=
      readComplex (run copyAssignments {s with pc:=0}).memory (rowBase initial) col at hv
    rw [run_memory] at hv
    exact hv.trans (h.values col hc)
  · intro j hj
    rw [hw j hj]
    exact hd.read_initial _ _ hL.sources_before_difference.1 j hj

end NLARootSeedRowUpdateMachine
end
