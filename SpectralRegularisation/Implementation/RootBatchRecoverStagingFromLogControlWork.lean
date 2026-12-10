module

public import SpectralRegularisation.Implementation.RootBatchOriginalLogAndStagingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Log
def recoverStaging:List Assignment:=[.literal 3 0,.literal 4 1,.literal 5 2,.literal 6 6,.add 178100 130800 3,.add 187302 130800 3,
  .mul 7 6 187302,.add 7 7 5,.add 8 107710 4,.mul 7 7 8,.add 187300 131202 7,.mul 7 187302 187302,.mul 7 7 5,
  .add 187301 187300 7,.add 187303 187301 7]
theorem recover_staging_at_log (s:MachineState)(pc:s.pc=0)(n G K:ℕ)(dim:s.indices 130800=n)(base:s.indices 131202=G)(cap:s.indices 107710=K):
    ∃f,execute (program recoverStaging) 15 s=some f ∧ Halted (program recoverStaging) f ∧
      OldNumeratorBuffer n f ∧ f.indices 178100=n ∧ f.indices 187300=recordBase n G (K+1) ∧
      f.indices 187303=recordBase n G (K+1)+4*(n*n) ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      ∀i, 8 < i → i∉[178100,187300,187301,187302,187303] → f.indices i=s.indices i:=by
  let f:=run recoverStaging s
  obtain ⟨go,stop,_⟩:=program_correct recoverStaging s pc
  refine ⟨f,go,stop,⟨?_,?_,?_⟩,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try solve | simp [f,recoverStaging,run,applyAssignment,destination,value,dim,base,cap,recordBase] <;> ring
  intro i hi hs
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
  rcases hs with ⟨h0,h1,h2,h3,h4⟩
  simp [f,recoverStaging,run,applyAssignment,destination,value,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne (show i≠3 by omega),Function.update_of_ne (show i≠4 by omega),Function.update_of_ne (show i≠5 by omega),
    Function.update_of_ne (show i≠6 by omega),Function.update_of_ne (show i≠7 by omega),Function.update_of_ne (show i≠8 by omega)]
end NLARootBatch.ReferenceTransport
end
