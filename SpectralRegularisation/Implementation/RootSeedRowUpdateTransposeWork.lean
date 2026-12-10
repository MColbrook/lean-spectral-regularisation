module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine

theorem transpose_phase (initial s : MachineState) (hL : Layout initial)
    (h : DescendingData initial s) :
    ∃ ticks f, execute NLAOrdinaryRectangularTransposeProgram.transposeProgram ticks
        {run transposeAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLAOrdinaryRectangularTransposeProgram.transposeProgram f ∧
      ticks ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock (initial.indices 0) (initial.indices 0) ∧
      TransposeData initial f := by
  let d := run transposeAssignments {s with pc:=0}
  obtain ⟨h0,h1,h2,h3⟩ := transpose_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (transposeBase initial) :=
    (h.toCommonData.setup transposeAssignments (by simp)).pc_transfer 0
  obtain ⟨ticks,f,he,hh,ht,hw,hm,hf⟩ :=
    transpose_kernel (initial.indices 0) (initial.indices 30) (transposeBase initial)
      hL.transpose_separation {d with pc:=0} rfl ⟨h0,h1,h2,h3⟩
  refine ⟨ticks,f,he,hh,ht,?_⟩
  constructor
  · exact hd.after_kernel hf hm (intermediate_order initial).2.2.1
      ((intermediate_order initial).1.trans (intermediate_order initial).2.1) le_rfl
  · intro j hj
    have hv := span_read {d with pc:=0} f (transposeBase initial)
      (initial.indices 0*initial.indices 0) (descendingBase initial) (initial.indices 0)
      hm (Or.inl le_rfl) j hj
    change readComplex f.memory (descendingBase initial) j=
      readComplex (run transposeAssignments {s with pc:=0}).memory (descendingBase initial) j at hv
    rw [run_memory] at hv
    exact hv.trans (h.values j hj)
  · intro col hc row hr
    rw [hw col hc row hr]
    exact hd.read_initial _ _ hL.sources_before_difference.2.1 _
      (by simpa only [Nat.mul_comm] using flat_index_lt (initial.indices 0) row col hr hc)

end NLARootSeedRowUpdateMachine
end
