module

public import SpectralRegularisation.Implementation.RootBatchExactHeadTransposeFieldWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadConjugateWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def conjFieldArgs (matrix:Bool):List Assignment:=[.literal 3 0,.add 187424 (if matrix then 113712 else 113707) 3,
  if matrix then .mul 187425 187200 181211 else .add 187425 187200 3]
def conjOutput (matrix:Bool):ℕ:=if matrix then 187412 else 187413
def conjugateField (matrix:Bool):=sequenceProgram (program (conjFieldArgs matrix)) (sequenceProgram conjugateNew (program (markPort (conjOutput matrix) 187426)))
theorem conjugate_field (matrix:Bool) (a:MachineState) (pc:a.pc=0):
    let count:=if matrix then a.indices 187200*a.indices 181211 else a.indices 187200
    let src:=a.indices (if matrix then 113712 else 113707)
    src+2*count≤a.indices 31 →
    ∃ t f,execute (conjugateField matrix) t a=some f ∧ Halted (conjugateField matrix) f ∧ t≤37*count+20 ∧
      f.indices (conjOutput matrix)=a.indices 31 ∧ f.indices 31=a.indices 31+2*count ∧
      (∀ j,j<count → NLAPolynomialDegree.readComplex f.memory (f.indices (conjOutput matrix)) j=star (NLAPolynomialDegree.readComplex a.memory src j)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,116100≤k → k∉[187424,187425,187426,conjOutput matrix] → f.indices k=a.indices k) ∧ ∀ k,83≤k → f.registers k=a.registers k:=by
  intro count src span
  let c:={run (conjFieldArgs matrix) a with pc:=0}
  obtain ⟨pre,pr,_⟩:=program_correct (conjFieldArgs matrix) a pc
  have P:c.indices 187424=src ∧ c.indices 187425=count ∧ c.indices 31=a.indices 31:=by
    cases matrix <;> simp [c,src,count,conjFieldArgs,run,applyAssignment,value,destination]
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  obtain ⟨v,b,go,hb,time,out,front,words,frame,ix,rr⟩:=conjugate_new_words c rfl src count P.1 P.2.1 (P.2.2.symm ▸ span)
  let h:={b with pc:=0}
  let f:=run (markPort (conjOutput matrix) 187426) h
  obtain ⟨last,stop,_⟩:=program_correct (markPort (conjOutput matrix) 187426) h rfl
  have fm:f.memory=b.memory:=run_memory _ _
  have ptr:f.indices (conjOutput matrix)=a.indices 31:=by
    simp [f,h,markPort,run,applyAssignment,value,destination,out,P.2.2]
  have top:f.indices 31=a.indices 31+2*count:=by
    cases matrix <;> simp [f,h,markPort,conjOutput,run,applyAssignment,value,destination,front,P.2.2]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre pr (execute_sequence _ _ _ _ _ _ _ go hb last),halted_sequence _ _ _ (halted_sequence _ _ _ stop),
    ?_,ptr,top,?_,?_,?_,?_⟩
  · change 3+1+(v+1+2)≤_;omega
  · intro j hj;change NLAPolynomialDegree.readComplex f.memory (f.indices (conjOutput matrix)) j=_;rw [fm,ptr,←P.2.2,words j hj,cm]
  · intro x hx;change f.memory x=_;rw [fm];exact (frame x (P.2.2.symm ▸ hx)).trans (congrFun cm x)
  · intro k hk skip
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    have fi:f.indices k=b.indices k:=by
      simp [f,h,markPort,run,applyAssignment,value,destination,Function.update_of_ne skip.2.2.2,Function.update_of_ne (show k≠3 by omega)]
    apply fi.trans ((ix k hk skip.2.2.1).trans _)
    cases matrix <;> simp [c,conjFieldArgs,run,applyAssignment,value,destination,Function.update_of_ne skip.1,
      Function.update_of_ne skip.2.1,Function.update_of_ne (show k≠3 by omega)]
  · intro k hk;exact (congrFun (run_reals (markPort (conjOutput matrix) 187426) h) k).trans ((rr k hk).trans (congrFun cr k))
end NLARootBatch.ExactHead
end
