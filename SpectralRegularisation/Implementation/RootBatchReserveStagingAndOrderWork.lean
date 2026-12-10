module

public import SpectralRegularisation.Implementation.RootBatchReserveRecurrentNumeratorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode
theorem reserve_original_staging_arrays {n:ℕ} (a:MachineState) (pc:a.pc=0) (size:a.indices 0=n):∃ f,
    execute (program reserveNArgs) 9 a=some f ∧ Halted (program reserveNArgs) f ∧
    f.indices 187300=a.indices 31 ∧ OldNumeratorBuffer n f ∧ f.indices 31=a.indices 31+4*(n*n) ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ f.indices 0=a.indices 0 ∧ ∀ k,5<k → k∉[31,187300,187301,187302,187303] → f.indices k=a.indices k:=by
  let f:=run reserveNArgs a
  obtain ⟨ex,hf,_⟩:=program_correct reserveNArgs a pc
  refine ⟨f,ex,hf,?_,⟨?_,?_,?_⟩,?_,run_memory _ _,run_reals _ _,?_,?_⟩
  all_goals try solve | simp [f,reserveNArgs,run,applyAssignment,destination,value,size] <;> ring
  intro k hk preserved
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at preserved
  rcases preserved with ⟨h0,h1,h2,h3,h4⟩
  simp [f,reserveNArgs,run,applyAssignment,destination,value,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega)]
end NLARootBatch.ReferenceTransport
end
