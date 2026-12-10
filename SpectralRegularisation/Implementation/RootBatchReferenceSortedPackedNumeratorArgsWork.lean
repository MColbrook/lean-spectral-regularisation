module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorMeaningWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors
/-- Present the completed original coefficient panel in the ABI of the
existing thin factorization. The adjacent oriented pole array is carried
in the group-consumer pole port. -/
def bindPackedNumerator (left : Bool) : List Assignment := [.literal 181237 0,
  .add 0 133022 181237,.add 1 (rowWidthPort left) 181237,
  .add 15 181230 181237,.add 132751 181231 181237,.literal 132810 0]

theorem prepare_packed_numerator (left : Bool) (s : MachineState) (pc : s.pc=0) :
    ∃ f, execute (program (bindPackedNumerator left)) 6 s=some f ∧ Halted (program (bindPackedNumerator left)) f ∧
      f.indices 0=s.indices 133022 ∧ f.indices 1=s.indices (rowWidthPort left) ∧
      f.indices 15=s.indices 181230 ∧ f.indices 132751=s.indices 181231 ∧ f.indices 132810=0 ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧
      ∀ k, k∉[181237,0,1,15,132751,132810] → f.indices k=s.indices k := by
  have h:=program_correct (bindPackedNumerator left) s pc
  refine ⟨_,h.1,h.2.1,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | cases left <;> simp [bindPackedNumerator,rowWidthPort,run,applyAssignment,destination,value])
  intro k out
  apply run_index_outside
  intro a ha eq
  exact out (by simpa [bindPackedNumerator,destination] using List.mem_map.mpr ⟨a,ha,eq.symm⟩)
end NLARootBatch.ReferenceTransport
end
