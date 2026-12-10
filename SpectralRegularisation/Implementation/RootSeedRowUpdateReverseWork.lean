module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine

theorem reverse_phase (initial s : MachineState) (h : DifferenceData initial s) :
    ∃ f, execute NLAPolynomialReverseMachine.reverseProgram (11*initial.indices 0+7)
        {run reverseAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLAPolynomialReverseMachine.reverseProgram f ∧ DescendingData initial f := by
  let d := run reverseAssignments {s with pc:=0}
  obtain ⟨h0,h15,h16⟩ := reverse_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (descendingBase initial) :=
    (h.toCommonData.setup reverseAssignments (by simp)).pc_transfer 0
  obtain ⟨f,he,hh,hw,hm,hf⟩ :=
    NLARootSeedToeplitzMachine.reverse_kernel (initial.indices 0)
      (differenceBase initial) (descendingBase initial) (reverse_separation initial)
      {d with pc:=0} rfl h0 h15 h16
  refine ⟨f,he,hh,?_⟩
  constructor
  · exact hd.after_kernel hf hm (intermediate_order initial).2.1
      (intermediate_order initial).1 le_rfl
  · intro j hj
    rw [hw j hj]
    change readComplex (run reverseAssignments {s with pc:=0}).memory
      (differenceBase initial) (initial.indices 0-1-j)=descendingWords initial j
    rw [run_memory]
    exact h.values _ (by omega)

end NLARootSeedRowUpdateMachine
end
