module

public import SpectralRegularisation.Implementation.RootBatchMomentScaledCopyWork
public import SpectralRegularisation.Implementation.RootBatchMomentPairSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def singletonDiagonalSource (a : MachineState) :=
  a.indices 192530+2*(a.indices 192501*a.indices 192407+a.indices 192501)
def singletonDiagonalAddress (a : MachineState) :=
  a.indices 192100+2*((a.indices 192104+a.indices 192501)*a.indices 192101+(a.indices 192104+a.indices 192501))
def singletonDiagonalArguments : List Assignment := [
  .literal 192511 1,.literal 192512 2,
  .mul 192516 192501 192407,.add 192516 192516 192501,.mul 192516 192516 192512,
  .add 185211 192530 192516,.add 185212 185211 192511,
  .add 192102 192104 192501,.mul 192515 192102 192101,.add 192515 192515 192102,
  .mul 192515 192515 192512,.add 185214 192100 192515,.add 185215 185214 192511]
def writeSingletonDiagonal := sequenceProgram (program singletonDiagonalArguments) scaledMomentCopy
def singletonDiagonalWrittenIndices : List ℕ :=
  [192511,192512,192515,192516,192102,185211,185212,185214,185215]
/-- Only the diagonal singleton slot is needed: a target has at most one
unresolved low pole. The source is the actual interleaved integer Gram bank. -/
theorem write_singleton_diagonal (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute writeSingletonDiagonal 20 a=some f ∧ Halted writeSingletonDiagonal f ∧
      NLAPolynomialDegree.readComplex f.memory (singletonDiagonalAddress a) 0=
        (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (singletonDiagonalSource a) 0 ∧
      (∀ x,x≠singletonDiagonalAddress a → x≠singletonDiagonalAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,k∉singletonDiagonalWrittenIndices → f.indices k=a.indices k) ∧
      (∀ k,k≠185220 → k≠185221 → f.registers k=a.registers k) := by
  obtain ⟨setup,hs,_⟩:=program_correct singletonDiagonalArguments a pc
  have cfg : let b:=run singletonDiagonalArguments a
      b.indices 185211=singletonDiagonalSource a ∧ b.indices 185212=singletonDiagonalSource a+1 ∧
      b.indices 185214=singletonDiagonalAddress a ∧ b.indices 185215=singletonDiagonalAddress a+1 := by
    simp [singletonDiagonalArguments,singletonDiagonalSource,singletonDiagonalAddress,
      run,applyAssignment,destination,value,Nat.mul_comm,Nat.mul_assoc]
  have bm : (run singletonDiagonalArguments a).memory=a.memory:=run_memory _ _
  have br : (run singletonDiagonalArguments a).registers=a.registers:=run_reals _ _
  have bi : ∀ k,k∉singletonDiagonalWrittenIndices → (run singletonDiagonalArguments a).indices k=a.indices k := by
    intro k outside
    apply run_index_outside
    intro ins member equal
    have all : singletonDiagonalArguments.all (fun ins=>decide (destination ins∈singletonDiagonalWrittenIndices))=true := by decide +kernel
    have hit:=of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    exact outside (equal ▸ hit)
  generalize eqState : run singletonDiagonalArguments a=b at setup hs cfg bm br bi
  let c:={b with pc:=0}
  obtain ⟨copy,hc⟩:=scaled_moment_copy_execute c rfl
  let f:=relocateState (program singletonDiagonalArguments).length (afterScaledMomentCopy c)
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
#print axioms write_singleton_diagonal
end NLARootBatch.MomentConstruction
end
