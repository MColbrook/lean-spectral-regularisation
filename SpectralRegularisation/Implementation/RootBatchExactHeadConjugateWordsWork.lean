module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork
public import SpectralRegularisation.Implementation.RootBatchPairTargetAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLALocalIterationMixedMomentConjugateData NLALocalIterationMixedMomentConjugateLoop
def conjugateArgs:List Assignment:=[.literal 3 0,.literal 116090 0,.literal 116091 1,.literal 116092 2,
  .add 116060 187425 3,.add 116061 187424 3,.add 116062 31 3,.literal 116070 0,.add 187426 31 3,
  .mul 4 187425 116092,.add 31 187426 4]
def conjugateNew:=sequenceProgram (program conjugateArgs) conjugateProgram
theorem conjugate_new_words (a:MachineState) (pc:a.pc=0) (src count:ℕ) (sp:a.indices 187424=src) (sz:a.indices 187425=count)
    (live:src+2*count≤a.indices 31):∃ t f,execute conjugateNew t a=some f ∧ Halted conjugateNew f ∧ t≤37*count+13 ∧
    f.indices 187426=a.indices 31 ∧ f.indices 31=a.indices 31+2*count ∧
    (∀ j,j<count → NLAPolynomialDegree.readComplex f.memory (a.indices 31) j=star (NLAPolynomialDegree.readComplex a.memory src j)) ∧
    (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,116100≤k → k≠187426 → f.indices k=a.indices k) ∧ ∀ k,83≤k → f.registers k=a.registers k:=by
  let b:=run conjugateArgs a
  let c:={b with pc:=0}
  obtain ⟨init,hi,_⟩:=program_correct conjugateArgs a pc
  have hc:Cache count src (a.indices 31) c:=by
    constructor <;> simp [c,b,conjugateArgs,run,applyAssignment,value,destination,sp,sz]
  have ctl:c.indices 116070=0 ∧ c.indices 187426=a.indices 31 ∧ c.indices 31=a.indices 31+2*count:=by
    simp [c,b,conjugateArgs,run,applyAssignment,value,destination,sz,Nat.mul_comm]
  obtain ⟨v,g,go,hg,tariff,G⟩:=conjugateProgram_correct count src (a.indices 31) c rfl hc ctl.1 live
  have gm:c.memory=a.memory:=run_memory _ _
  have front:g.indices 31=c.indices 31:=by
    apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init hi go,halted_sequence _ _ _ hg,?_,
    (G.indices _ (by decide) (by decide)).trans ctl.2.1,front.trans ctl.2.2,?_,?_,?_,?_⟩
  · have len:conjugateArgs.length=11:=rfl;omega
  · intro j hj;change NLAPolynomialDegree.readComplex g.memory _ _=_;rw [G.words _ hj,gm]
  · intro x hx;exact (G.memory x (Or.inl hx)).trans (congrFun gm x)
  · intro k hk ne;apply (G.indices k (by omega) (by omega)).trans
    change (run conjugateArgs a).indices k=a.indices k
    apply run_index_outside;simp [conjugateArgs,destination];omega
  · intro k hk;exact (G.registers k hk).trans (congrFun (run_reals conjugateArgs a) k)
end NLARootBatch.ExactHead
end
