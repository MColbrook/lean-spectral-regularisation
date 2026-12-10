module

public import SpectralRegularisation.Implementation.RootBatchCompleteDescriptorArenasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def freezeDescriptorFloor : List Assignment := [.literal 183042 0,.add 183049 31 183042]
def initializeCompleteDescriptorArenas := sequenceProgram (program allocateTwoCompleteDescriptorArenas)
  (program freezeDescriptorFloor)

theorem initialize_complete_descriptor_arenas (a : MachineState) (pc : a.pc = 0) :
    ∃ f, execute initializeCompleteDescriptorArenas 11 a = some f ∧
      Halted initializeCompleteDescriptorArenas f ∧
      f.indices 183040 = a.indices 31 ∧
      f.indices 183041 = a.indices 31+21*(a.indices 180012+1) ∧
      f.indices 31 = a.indices 31+42*(a.indices 180012+1) ∧
      f.indices 183049 = f.indices 31 ∧ f.memory = a.memory ∧ f.registers = a.registers ∧
      (∀ k, k ∉ allocateTwoCompleteDescriptorArenas.map destination → k ≠ 183049 →
        f.indices k = a.indices k) := by
  obtain ⟨first,halt,right,left,front,mem,regs,ix⟩ := allocate_two_complete_descriptor_arenas a pc
  let c := {run allocateTwoCompleteDescriptorArenas a with pc := 0}
  obtain ⟨second,stop,_⟩ := program_correct freezeDescriptorFloor c rfl
  let f := run freezeDescriptorFloor c
  have same (k : ℕ) (scratch : k ≠ 183042) (floor : k ≠ 183049) : f.indices k = c.indices k := by
    simp [f,run,freezeDescriptorFloor,applyAssignment,destination,value,
      Function.update_of_ne scratch,Function.update_of_ne floor]
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first halt second,halted_sequence _ _ _ stop,
    (same 183040 (by decide) (by decide)).trans right,(same 183041 (by decide) (by decide)).trans left,
    (same 31 (by decide) (by decide)).trans front,?_,(run_memory _ _).trans mem,
    (run_reals _ _).trans regs,?_⟩
  · change f.indices 183049 = f.indices 31
    simp [f,run,freezeDescriptorFloor,applyAssignment,destination,value]
  · intro k outside notFloor
    have notScratch : k ≠ 183042 := by
      intro eq; subst k; exact outside (by simp [allocateTwoCompleteDescriptorArenas,destination])
    exact (same k notScratch notFloor).trans (ix k outside)

end NLARootBatch.TriangularPreparation
end

