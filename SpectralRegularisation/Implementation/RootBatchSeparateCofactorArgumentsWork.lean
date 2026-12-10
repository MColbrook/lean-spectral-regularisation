module

public import SpectralRegularisation.Implementation.RootBatchFastSeparateCofactorChoicesWork
public import SpectralRegularisation.Implementation.RootBatchCaptureCofactorPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAFFTClientResolventQueryCofactorProgram
def queryArgs (right:Bool):List Assignment:=[.literal 3 0,.add 47600 187200 3,.add 47601 (if right then 187201 else 187202) 3,
  .add 47602 187170 3,.add 47603 (if right then 187173 else 187171) 3,.add 47604 (if right then 187172 else 187173) 3,
  .add 47605 (if right then 187171 else 187172) 3,.add 47606 31 3,.add 47608 (if right then 187202 else 187201) 3,
  .add 47609 187200 3,.add 47610 113707 3]
def outputPort (right:Bool):ℕ:=if right then 113711 else 113712
def queryReturn (right:Bool):List Assignment:=[.literal 3 0,.add (outputPort right) 15 3,.add 31 17 3]
def singleQuery (right:Bool):=sequenceProgram (program (queryArgs right)) (sequenceProgram (cofactorProgram right 32) (program (queryReturn right)))
structure QueryArgs (right:Bool) (a b:MachineState):Prop where
  order:b.indices 47600=a.indices 187200
  dimension:b.indices 47601=a.indices (if right then 187201 else 187202)
  pole:b.indices 47602=a.indices 187170
  first:b.indices 47603=a.indices (if right then 187173 else 187171)
  second:b.indices 47604=a.indices (if right then 187172 else 187173)
  third:b.indices 47605=a.indices (if right then 187171 else 187172)
  start:b.indices 47606=a.indices 31
  inner:b.indices 47608=a.indices (if right then 187202 else 187201)
  count:b.indices 47609=a.indices 187200
  queries:b.indices 47610=a.indices 113707
theorem enter_single_query (right:Bool) (a:MachineState) (pc:a.pc=0):∃ b,execute (program (queryArgs right)) 11 a=some b ∧
    Halted (program (queryArgs right)) b ∧ b.memory=a.memory ∧ b.registers=a.registers ∧ QueryArgs right a b ∧
    ∀ k,47610<k → b.indices k=a.indices k:=by
  let b:=run (queryArgs right) a
  obtain ⟨go,h,_⟩:=program_correct (queryArgs right) a pc
  refine ⟨b,go,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · cases right <;> constructor <;> simp [b,queryArgs,run,applyAssignment,destination,NLANaturalIndexCode.value]
  · intro k hi;apply run_index_outside;cases right <;> simp [queryArgs,destination] <;> omega
theorem leave_single_query (right:Bool) (a:MachineState) (pc:a.pc=0):∃ f,execute (program (queryReturn right)) 3 a=some f ∧
    Halted (program (queryReturn right)) f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    f.indices (outputPort right)=a.indices 15 ∧ f.indices 31=a.indices 17 ∧ ∀ k,31<k → k≠outputPort right → f.indices k=a.indices k:=by
  let f:=run (queryReturn right) a
  obtain ⟨go,h,_⟩:=program_correct (queryReturn right) a pc
  refine ⟨f,go,h,run_memory _ _,run_reals _ _,?_,?_,?_⟩
  · cases right <;> simp [f,queryReturn,outputPort,run,applyAssignment,destination,NLANaturalIndexCode.value]
  · cases right <;> simp [f,queryReturn,outputPort,run,applyAssignment,destination,NLANaturalIndexCode.value]
  · intro k hi ne;apply run_index_outside;cases right <;> simp [queryReturn,outputPort,destination] at ne ⊢ <;> omega
end NLARootBatch.Pairing
end
