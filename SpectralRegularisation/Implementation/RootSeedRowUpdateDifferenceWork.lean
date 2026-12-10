module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine

theorem difference_phase (initial s : MachineState) (hL : Layout initial)
    (h : CommonData initial s (differenceBase initial)) :
    ∃ ticks f, execute NLARealWordSubtract.subtractProgram ticks
        {run differenceAssignments {s with pc:=0} with pc:=0}=some f ∧
      Halted NLARealWordSubtract.subtractProgram f ∧ ticks ≤ 18*initial.indices 0+7 ∧
      DifferenceData initial f := by
  let d := run differenceAssignments {s with pc:=0}
  obtain ⟨h0,h15,h16,h17⟩ := difference_values (h.allocated.pc_transfer 0)
  have hd : CommonData initial {d with pc:=0} (differenceBase initial) :=
    (h.setup differenceAssignments (by simp)).pc_transfer 0
  obtain ⟨ticks,f,he,hh,ht,hw,hm,hf⟩ :=
    difference_kernel (initial.indices 0) (initial.indices 26) (initial.indices 91050)
      (differenceBase initial) hL.difference_inputs.1 hL.difference_inputs.2
      {d with pc:=0} rfl h0 h15 h16 h17
  refine ⟨ticks,f,he,hh,ht,?_⟩
  constructor
  · exact hd.after_kernel hf hm (intermediate_order initial).1 le_rfl le_rfl
  · intro j hj
    rw [hw j hj]
    rw [hd.read_initial _ _ hL.difference_inputs.1 j hj,
      hd.read_initial _ _ hL.difference_inputs.2 j hj]

end NLARootSeedRowUpdateMachine
end
