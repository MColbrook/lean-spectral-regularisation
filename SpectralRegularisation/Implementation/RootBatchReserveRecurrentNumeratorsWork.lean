module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork
public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode
/-- The two persistent original-label cofactor source arrays precede the reference descriptors. -/
def reserveNArgs:List Assignment:=[.literal 3 0,.literal 4 2,.add 187302 0 3,.add 187300 31 3,
  .mul 5 187302 187302,.mul 5 5 4,.add 187301 187300 5,.add 187303 187301 5,.add 31 187303 3]
structure OldNumeratorBuffer (n:ℕ) (f:MachineState):Prop where
  order:f.indices 187302=n
  split:f.indices 187301=f.indices 187300+2*(n*n)
  cutoff:f.indices 187303=f.indices 187301+2*(n*n)
theorem reserve_recurrent_numerators {n:ℕ} (a:MachineState) (pc:a.pc=0) (size:a.indices 0=n):∃ f,
    execute (program reserveNArgs) 9 a=some f ∧ Halted (program reserveNArgs) f ∧
    f.indices 187300=a.indices 31 ∧ OldNumeratorBuffer n f ∧ f.indices 31=a.indices 31+4*(n*n) ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,5<k → k∉[31,187300,187301,187302,187303] → f.indices k=a.indices k:=by
  let f:=run reserveNArgs a
  obtain ⟨ex,hf,_⟩:=program_correct reserveNArgs a pc
  refine ⟨f,ex,hf,?_,⟨?_,?_,?_⟩,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try solve | simp [f,reserveNArgs,run,applyAssignment,destination,value,size] <;> ring
  intro k hk preserved
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at preserved
  rcases preserved with ⟨h0,h1,h2,h3,h4⟩
  simp [f,reserveNArgs,run,applyAssignment,destination,value,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega)]
end NLARootBatch.ReferenceTransport
end
