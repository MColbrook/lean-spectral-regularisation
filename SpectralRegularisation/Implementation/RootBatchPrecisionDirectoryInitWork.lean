module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Allocate at most five words per reference label and hand the actual
sorter output pointer/count to the fixed occupied-group loop. -/
def directoryInit : List Assignment := [
  .literal 180014 0,.literal 180003 1,.literal 180004 3,
  .literal 180000 0,.literal 180012 0,
  .add 180001 114310 180014,.add 180002 114352 180014,.add 180013 31 180014,
  .literal 180007 5,.mul 180008 180001 180007,.add 31 180013 180008]

theorem initialize_precision_directory (a : MachineState) (pc : a.pc = 0) :
    ∃ f, execute (program directoryInit) 11 a = some f ∧ Halted (program directoryInit) f ∧
      f.memory = a.memory ∧ f.registers = a.registers ∧
      f.indices 180001 = a.indices 114310 ∧ f.indices 180002 = a.indices 114352 ∧
      f.indices 180003 = 1 ∧ f.indices 180004 = 3 ∧ f.indices 180000 = 0 ∧ f.indices 180012 = 0 ∧
      f.indices 180013 = a.indices 31 ∧ f.indices 31 = a.indices 31+5*a.indices 114310 ∧
      (∀ k, k ∉ directoryInit.map destination → f.indices k = a.indices k) := by
  obtain ⟨trace,halt,_⟩ := program_correct directoryInit a pc
  refine ⟨run directoryInit a,trace,halt,run_memory _ _,run_reals _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | simp [NLANaturalIndexCode.run,directoryInit,applyAssignment,destination,value,Nat.mul_comm])
  intro k outside
  apply run_index_outside
  intro assignment member equal
  exact outside (List.mem_map.mpr ⟨assignment,member,equal.symm⟩)

end NLARootBatch.PrecisionGroups
end
