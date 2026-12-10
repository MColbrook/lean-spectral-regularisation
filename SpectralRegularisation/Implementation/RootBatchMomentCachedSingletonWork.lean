module

public import SpectralRegularisation.Implementation.RootBatchMomentScaledCopyWork
public import SpectralRegularisation.Implementation.RootBatchMomentPairSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def singletonMomentSource (a : MachineState) := coarseMomentProductBase a+2*a.indices 192500
def singletonMomentAddress (a : MachineState) := a.indices 192100+
  2*((a.indices 192104+a.indices 192501)*a.indices 192101+coarseMomentFeatureId a)
def cachedSingletonArguments : List Assignment := [
  .literal 192510 0,.literal 192511 1,.literal 192512 2,.literal 192513 4,.literal 192514 6,
  .mul 192103 192400 192407,.add 192103 192103 192401,
  .mul 192103 192103 192408,.add 192103 192103 192405,
  .add 192102 192104 192501,
  .mul 192515 192102 192101,.add 192515 192515 192103,
  .mul 192515 192515 192512,.add 185214 192100 192515,.add 185215 185214 192511,
  .mul 192516 192103 192201,.add 192516 192200 192516,
  .mul 192517 192408 192512,.add 192516 192516 192517,
  .mul 192517 192402 192514,.add 192516 192516 192517,
  .mul 192517 192403 192513,.add 192516 192516 192517,
  .mul 192517 192500 192512,.add 185211 192516 192517,.add 185212 185211 192511]
def writeCachedSingletonMoment := sequenceProgram (program cachedSingletonArguments) scaledMomentCopy
def cachedSingletonWrittenIndices : List ℕ :=
  [192510,192511,192512,192513,192514,192515,192516,192517,192102,192103,185211,185212,185214,185215]
/-- Directly scale the cached row product into the singleton/Taylor atlas
slot. No unit vector or support scan is constructed for this operation. -/
theorem write_cached_singleton_moment (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute writeCachedSingletonMoment 33 a=some f ∧ Halted writeCachedSingletonMoment f ∧
      NLAPolynomialDegree.readComplex f.memory (singletonMomentAddress a) 0=
        (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (singletonMomentSource a) 0 ∧
      (∀ x,x≠singletonMomentAddress a → x≠singletonMomentAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,k∉cachedSingletonWrittenIndices → f.indices k=a.indices k) ∧
      (∀ k,k≠185220 → k≠185221 → f.registers k=a.registers k) := by
  obtain ⟨setup,hs,_⟩:=program_correct cachedSingletonArguments a pc
  have cfg : let b:=run cachedSingletonArguments a
      b.indices 185211=singletonMomentSource a ∧ b.indices 185212=singletonMomentSource a+1 ∧
      b.indices 185214=singletonMomentAddress a ∧ b.indices 185215=singletonMomentAddress a+1 := by
    simp [cachedSingletonArguments,singletonMomentSource,singletonMomentAddress,coarseMomentProductBase,
      coarseMomentFeatureId,run,applyAssignment,destination,value,Nat.mul_comm,Nat.mul_assoc]
  have bm : (run cachedSingletonArguments a).memory=a.memory:=run_memory _ _
  have br : (run cachedSingletonArguments a).registers=a.registers:=run_reals _ _
  have bi : ∀ k,k∉cachedSingletonWrittenIndices → (run cachedSingletonArguments a).indices k=a.indices k := by
    intro k outside
    apply run_index_outside
    intro ins member equal
    have all : cachedSingletonArguments.all (fun ins=>decide (destination ins∈cachedSingletonWrittenIndices))=true := by decide +kernel
    have hit:=of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    exact outside (equal ▸ hit)
  generalize eqState : run cachedSingletonArguments a=b at setup hs cfg bm br bi
  let c:={b with pc:=0}
  obtain ⟨copy,hc⟩:=scaled_moment_copy_execute c rfl
  let f:=relocateState (program cachedSingletonArguments).length (afterScaledMomentCopy c)
  have src : c.indices 185212=c.indices 185211+1 := by rw [cfg.1,cfg.2.1]
  have dst : c.indices 185215=c.indices 185214+1 := by rw [cfg.2.2.1,cfg.2.2.2]
  have data:=scaled_moment_copy_value c src dst
  obtain ⟨mem,ix,re⟩:=scaled_moment_copy_frames c
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ setup hs copy,halted_sequence _ _ _ hc,?_,?_,?_,?_⟩
  · simpa only [f,relocateState,c,cfg.1,cfg.2.2.1,bm,br] using data
  · intro x h0 h1
    exact (mem x (by simpa only [c,cfg.2.2.1] using h0)
      (by simpa only [c,cfg.2.2.2] using h1)).trans (congrFun bm x)
  · intro k outside
    exact (congrFun ix k).trans (bi k outside)
  · intro k h0 h1
    exact (re k h0 h1).trans (congrFun br k)
#print axioms write_cached_singleton_moment
end NLARootBatch.MomentConstruction
end
