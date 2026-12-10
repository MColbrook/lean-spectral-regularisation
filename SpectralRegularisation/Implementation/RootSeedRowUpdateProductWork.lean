module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine
open scoped BigOperators

theorem product_phase (initial s : MachineState) (h : TransposeData initial s) :
    ∃ f, execute NLAOrdinaryRectangularProductProgram.matrixProgram
        (NLAOrdinaryRectangularProductProgram.clock 1 (initial.indices 0))
        {run productAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLAOrdinaryRectangularProductProgram.matrixProgram f ∧ RowData initial f := by
  let d := run productAssignments {s with pc:=0}
  obtain ⟨h0,h1,h2,h3,h4⟩ := product_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (rowBase initial) :=
    (h.toCommonData.setup productAssignments (by simp)).pc_transfer 0
  obtain ⟨f,he,hh,hw,hm,hf⟩ :=
    NLARootSeedKrylovMachine.product_kernel (initial.indices 0) (transposeBase initial)
      (descendingBase initial) (rowBase initial) (product_separations initial).1
      (product_separations initial).2 {d with pc:=0} rfl h0 h1 h2 h3 h4
  refine ⟨f,he,hh,?_⟩
  constructor
  · exact hd.after_kernel hf hm (intermediate_order initial).2.2.2.1
      ((intermediate_order initial).1.trans
        ((intermediate_order initial).2.1.trans (intermediate_order initial).2.2.1)) le_rfl
  · intro col hc
    rw [hw col hc]
    change (∑ j ∈ Finset.range (initial.indices 0),
      readComplex (run productAssignments {s with pc:=0}).memory (transposeBase initial)
          (col*initial.indices 0+j)*
        readComplex (run productAssignments {s with pc:=0}).memory (descendingBase initial) (j*1+0))=_
    rw [run_memory]
    unfold rowWords
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < initial.indices 0 := Finset.mem_range.mp hj
    rw [show col*initial.indices 0+j=initial.indices 0*col+j by ring,
      h.transpose col hc j hj',show j*1+0=j by omega,h.descending j hj',mul_comm]

end NLARootSeedRowUpdateMachine
end
