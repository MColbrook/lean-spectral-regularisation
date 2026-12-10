module

public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork
public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def oldWidth (left:Bool):ℕ:=if left then 181211 else 181210
def freshInput (left:Bool):ℕ:=if left then 181213 else 181212
def stagedInput (left:Bool):ℕ:=if left then 187301 else 187300
def refillArgs (left:Bool):List Assignment:=[.literal 3 0,.mul 0 187302 (oldWidth left),
  .add 15 (freshInput left) 3,.add 16 (stagedInput left) 3]
def refillSide (left:Bool):=sequenceProgram (program (refillArgs left)) NLAComplexArrayCopy.copyProgram
theorem refill_numerator_side (left:Bool) (a:MachineState) (pc:a.pc=0):
    let N:=a.indices 187302*a.indices (oldWidth left)
    let dst:=a.indices (stagedInput left)
    let src:=a.indices (freshInput left)
    dst+2*N≤src →∃ t f,execute (refillSide left) t a=some f ∧ Halted (refillSide left) f ∧ t≤12*N+21 ∧
      (∀ k<N,NLAPolynomialDegree.readComplex f.memory dst k=NLAPolynomialDegree.readComplex a.memory src k) ∧
      (∀ x,x<dst ∨ dst+2*N≤x → f.memory x=a.memory x) ∧
      (∀ k,20≤k → k∉[33500,33501,33502,33503] → f.indices k=a.indices k) ∧ ∀ k,9≤k → f.registers k=a.registers k:=by
  intro N dst src before
  let c:={run (refillArgs left) a with pc:=0}
  obtain ⟨init,st,_⟩:=program_correct (refillArgs left) a pc
  have mem:c.memory=a.memory:=run_memory _ _
  have metadata:c.indices 0=N ∧ c.indices 15=src ∧ c.indices 16=dst:=by
    cases left <;> simp [c,refillArgs,oldWidth,freshInput,stagedInput,run,applyAssignment,destination,value,N,src,dst]
  have saved (k:ℕ) (hi:20≤k):c.indices k=a.indices k:=by
    simp [c,refillArgs,run,applyAssignment,destination,value,Function.update_of_ne (show k≠0 by omega),Function.update_of_ne (show k≠3 by omega),
      Function.update_of_ne (show k≠15 by omega),Function.update_of_ne (show k≠16 by omega)]
  obtain ⟨t,f,go,hf,_,time,_,_,_,words,frame,ix,rr⟩:=NLAComplexArrayCopy.copyProgram_correct N src dst (Or.inl before) c rfl metadata.1 metadata.2.1 metadata.2.2
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init st go,halted_sequence _ _ _ hf,by change 4+1+t≤_;omega,?_,?_,
    fun k hk skip=>(ix k hk skip).trans (saved k hk),fun k hk=>(rr k hk).trans (congrFun (run_reals (refillArgs left) a) k)⟩
  · intro k hk;exact (words k hk).trans (congrArg (fun m=>NLAPolynomialDegree.readComplex m src k) mem)
  · intro x hx;exact (frame x hx).trans (congrFun mem x)
end NLARootBatch.ReferenceTransport
end
