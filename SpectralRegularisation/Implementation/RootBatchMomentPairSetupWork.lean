module

public import SpectralRegularisation.Implementation.RootBatchMomentArenaEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def coarseMomentFeatureId (a : MachineState) :=
  (a.indices 192400*a.indices 192407+a.indices 192401)*a.indices 192408+a.indices 192405
def fineMomentFeatureId (a : MachineState) :=
  (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+a.indices 192406
def fineMomentFeatureBase (a : MachineState) :=
  a.indices 192300+2*((a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192407*a.indices 192408)
def coarseMomentProductBase (a : MachineState) :=
  a.indices 192200+coarseMomentFeatureId a*a.indices 192201+
    2*a.indices 192408+6*a.indices 192402+4*a.indices 192403
def pairMomentArguments : List Assignment := [
  .literal 192420 0,.literal 192421 2,.literal 192422 4,.literal 192423 6,
  .mul 192424 190345 192407,.add 192424 192424 190436,
  .mul 192425 192424 192407,.mul 192425 192425 192408,.mul 192425 192425 192421,
  .add 185352 192300 192425,.add 185350 190482 192420,.add 185351 190483 192420,
  .add 185353 192408 192420,.add 185354 192406 192420,.add 185355 192404 192420,
  .mul 192103 192400 192407,.add 192103 192103 192401,.mul 192103 192103 192408,
  .add 192103 192103 192405,.mul 192426 192103 192201,.add 192426 192200 192426,
  .mul 192427 192421 192408,.mul 192428 192423 192402,.mul 192429 192422 192403,
  .add 185356 192426 192427,.add 185356 185356 192428,.add 185356 185356 192429,
  .mul 192102 192424 192408,.add 192102 192102 192406]
structure PairMomentPrepared (a f : MachineState) : Prop where
  labels : f.indices 185350=a.indices 190482
  count : f.indices 185351=a.indices 190483
  features : f.indices 185352=fineMomentFeatureBase a
  width : f.indices 185353=a.indices 192408
  column : f.indices 185354=a.indices 192406
  inverse : f.indices 185355=a.indices 192404
  product : f.indices 185356=coarseMomentProductBase a
  alpha : f.indices 192102=fineMomentFeatureId a
  beta : f.indices 192103=coarseMomentFeatureId a
  front : f.indices 31=a.indices 31
  memory : f.memory=a.memory
  reals : f.registers=a.registers
theorem prepare_pair_moment (a : MachineState) (pc : a.pc=0) :
    execute (program pairMomentArguments) 29 a=some (run pairMomentArguments a) ∧
      Halted (program pairMomentArguments) (run pairMomentArguments a) ∧
      PairMomentPrepared a (run pairMomentArguments a) := by
  obtain ⟨ex,halt,_⟩ := program_correct pairMomentArguments a pc
  refine ⟨ex,halt,?_⟩
  constructor <;>
    simp [pairMomentArguments,coarseMomentFeatureId,fineMomentFeatureId,fineMomentFeatureBase,
      coarseMomentProductBase,run,applyAssignment,destination,value,Nat.mul_comm,Nat.mul_assoc]
#print axioms prepare_pair_moment
end NLARootBatch.MomentConstruction
end
