module

public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalGatherWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLANaturalIndexCode
def queryAddressArgs:List Assignment:=[
 .literal 3 0,.literal 4 2,
 .mul 5 187207 187202,.mul 5 5 4,.add 187213 187205 5,
 .mul 5 5 187201,.add 187214 187204 5,
 .mul 5 187207 187201,.mul 5 5 4,.add 187215 187203 5,
 .add 187220 31 3,.mul 5 187201 4,.add 187221 187220 5,
 .mul 5 187207 4,.add 187222 187206 5]
structure QueryRows (a f:MachineState):Prop where
  left:f.indices 187213=a.indices 187205+2*(a.indices 187207*a.indices 187202)
  deriv:f.indices 187214=a.indices 187204+2*(a.indices 187207*(a.indices 187202*a.indices 187201))
  right:f.indices 187215=a.indices 187203+2*(a.indices 187207*a.indices 187201)
  work:f.indices 187220=a.indices 31
  scalar:f.indices 187221=a.indices 31+2*a.indices 187201
  output:f.indices 187222=a.indices 187206+2*a.indices 187207
theorem target_addresses (a:MachineState) (pc:a.pc=0):∃ f,
    execute (program queryAddressArgs) 15 a=some f ∧ Halted (program queryAddressArgs) f ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ QueryRows a f ∧
    ∀ k,5<k → k∉[187213,187214,187215,187220,187221,187222] → f.indices k=a.indices k:=by
  let f:=run queryAddressArgs a
  obtain ⟨go,hf,_⟩:=program_correct queryAddressArgs a pc
  refine ⟨f,go,hf,run_memory _ _,run_reals _ _,?_,?_⟩
  · constructor <;> simp [f,queryAddressArgs,run,applyAssignment,destination,NLANaturalIndexCode.value] <;> ring
  · intro k hk skip
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    rcases skip with ⟨h1,h2,h3,h4,h5,h6⟩
    simp [f,queryAddressArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,
      Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,
      Function.update_of_ne h4,Function.update_of_ne h5,Function.update_of_ne h6,
      Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega)]
end NLARootBatch.Pairing
end
