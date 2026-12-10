module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork
public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
open NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeExecution
def transposeSetup:List Assignment:=[.literal 3 0,.literal 4 2,.add 3200 187180 3,.add 3201 187181 3,
  .add 3202 187182 3,.mul 5 187181 4,.add 3203 31 5,.add 187183 3203 3]
def transposeReturn:List Assignment:=[.literal 3 0,.add 31 17 3]
def transposeAtFront:=sequenceProgram (program transposeSetup) (sequenceProgram NLAOrdinaryRectangularTransposeProgram.transposeProgram (program transposeReturn))
theorem transpose_at_front (m n u:ℕ) (a:MachineState) (pc:a.pc=0)
    (rows:a.indices 187180=m) (cols:a.indices 187181=n) (src:a.indices 187182=u) (live:u+2*m*n≤a.indices 31):
    let out:=a.indices 31+2*n
    ∃ t f,execute transposeAtFront t a=some f ∧ Halted transposeAtFront f ∧ t≤21*(m*n+n+1)+12 ∧
      f.indices 187183=out ∧ f.indices 31=out+2*m*n ∧
      (∀ i<m,∀ j<n,NLAPolynomialDegree.readComplex f.memory out (m*j+i)=NLAPolynomialDegree.readComplex a.memory u (n*i+j)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,3260≤k → k≠187183 → f.indices k=a.indices k) ∧
      ∀ k,1≤k → f.registers k=a.registers k:=by
  intro out
  let c:={run transposeSetup a with pc:=0}
  obtain ⟨first,st,_⟩:=program_correct transposeSetup a pc
  have setup:Inputs m n u out c:=by constructor <;> simp [c,transposeSetup,run,applyAssignment,destination,value,rows,cols,src,out,Nat.mul_comm]
  have outp:c.indices 187183=out:=by simp [c,transposeSetup,run,applyAssignment,destination,value,cols,out,Nat.mul_comm]
  have front (k:ℕ) (hi:3260≤k) (ne:k≠187183):c.indices k=a.indices k:=by
    simp [c,transposeSetup,run,applyAssignment,destination,value,Function.update_of_ne ne,
      Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega),
      Function.update_of_ne (show k≠3200 by omega),Function.update_of_ne (show k≠3201 by omega),Function.update_of_ne (show k≠3202 by omega),Function.update_of_ne (show k≠3203 by omega)]
  have safe:Separated m n u out:=Or.inr (by dsimp [out];nlinarith only [live])
  obtain ⟨v,b,ex,halt,_,cost,_,_,_,endptr,words,frame,ix,rr⟩:=transposeProgram_correct m n u out safe c rfl setup
  let d:={b with pc:=0}
  obtain ⟨ret,stop,_⟩:=program_correct transposeReturn d rfl
  let f:=run transposeReturn d
  have ptr:f.indices 31=out+2*m*n:=by simp [f,transposeReturn,run,applyAssignment,destination,value,d,endptr]
  have stable (k:ℕ) (hk:3260≤k):f.indices k=b.indices k:=by simp [f,transposeReturn,run,applyAssignment,destination,value,d,
    Function.update_of_ne (show k≠31 by omega),Function.update_of_ne (show k≠3 by omega)]
  have chain:=execute_sequence _ _ _ _ _ _ _ ex halt ret
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first st chain,halted_sequence _ _ _ (halted_sequence _ _ _ stop),?_,
    (stable _ (by decide)).trans ((ix _ (by decide)).trans outp),ptr,?_,?_,fun k hk ne=>(stable k hk).trans ((ix k hk).trans (front k hk ne)),
    fun k hk=>(congrFun (run_reals transposeReturn d) k).trans ((rr k hk).trans (congrFun (run_reals transposeSetup a) k))⟩
  · change 8+1+(v+1+2)≤_;have bound:=transposeClock_le_linear m n;omega
  · intro i hi j hj;exact words j hj i hi
  · intro x hx;exact frame x (Or.inl (by dsimp [out];omega))
end NLARootBatch.Pairing
end
