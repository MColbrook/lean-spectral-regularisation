module

public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork
public import SpectralRegularisation.Implementation.RootOldPoleSeedFactsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def targetEnvelope (n L:ℕ):ℕ:=(256*n*L)^8
def targetEnvelopeArgs:List Assignment:=[.literal 184250 256,.literal 184251 8,.literal 184252 2,.mul 184253 184250 177003,.mul 184253 184253 91010,
  .mul 184253 184253 184253,.mul 184253 184253 184253,.mul 184253 184253 184253,.mul 184254 184251 177003,.mul 184254 184253 184254,.add 140 184254 184252]
theorem prepare_target_envelope (a:MachineState) (pc:a.pc=0):
    let f:=run targetEnvelopeArgs a
    let h:=targetEnvelope (a.indices 177003) (a.indices 91010)
    execute (program targetEnvelopeArgs) 11 a=some f ∧ Halted (program targetEnvelopeArgs) f ∧
      f.indices 184253=h ∧ f.indices 140=h*(8*a.indices 177003)+2 ∧
      (2:ℝ)^h=NLARootOldPoleSeedFacts.paperH (a.indices 177003) a ∧ f.memory=a.memory ∧ f.registers=a.registers:=by
  intro f h;obtain ⟨ex,hh,_⟩:=program_correct targetEnvelopeArgs a pc
  refine ⟨ex,hh,?_,?_,rfl,run_memory _ _,run_reals _ _⟩ <;> simp [h,f,targetEnvelope,targetEnvelopeArgs,run,applyAssignment,destination,value] <;> ring_nf <;> simp
end NLARootBatch.Packed
end
