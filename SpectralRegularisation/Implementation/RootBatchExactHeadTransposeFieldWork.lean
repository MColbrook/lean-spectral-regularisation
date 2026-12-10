module

public import SpectralRegularisation.Implementation.RootBatchPairTransposeSourceWork
public import SpectralRegularisation.Implementation.RootBatchFastExactHeadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Pairing NLAFFTClientCauchyDenseCanonicalData
def transposePorts (m n u:ℕ):List Assignment:=[.literal 3 0,.add 187180 m 3,.add 187181 n 3,.add 187182 u 3]
def markPort (dst src:ℕ):List Assignment:=[.literal 3 0,.add dst src 3]
def transposeField (m n u dst:ℕ):=sequenceProgram (program (transposePorts m n u)) (sequenceProgram transposeAtFront (program (markPort dst 187183)))
theorem transpose_field (m n src dst:ℕ) (a:MachineState) (pc:a.pc=0)
    (mp np up:ℕ) (reserved:∀ p,p∈[mp,np,up] → 3<p ∧ p∉[187180,187181,187182])
    (safe:dst≠31) (rows:a.indices mp=m) (cols:a.indices np=n) (ptr:a.indices up=src)
    (live:src+2*(m*n)≤a.indices 31):
    ∃ t f,execute (transposeField mp np up dst) t a=some f ∧ Halted (transposeField mp np up dst) f ∧
      t≤21*(m*n+n+1)+20 ∧ f.indices dst=a.indices 31+2*n ∧ f.indices 31=a.indices 31+2*n+2*(m*n) ∧
      rawMatrix f.memory (f.indices dst) n m=(rawMatrix a.memory src m n).transpose ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,3260≤k → k∉[187180,187181,187182,187183,dst] → f.indices k=a.indices k) ∧
      ∀ k,1≤k → f.registers k=a.registers k:=by
  let c:={run (transposePorts mp np up) a with pc:=0}
  obtain ⟨pre,hp,_⟩:=program_correct (transposePorts mp np up) a pc
  obtain ⟨m3,ms⟩:=reserved mp (by simp)
  obtain ⟨n3,ns⟩:=reserved np (by simp)
  obtain ⟨u3,us⟩:=reserved up (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ms ns us
  have P:c.indices 187180=m ∧ c.indices 187181=n ∧ c.indices 187182=src:=by
    simp [c,transposePorts,run,applyAssignment,value,destination,Function.update_of_ne (show mp≠3 by omega),
      Function.update_of_ne (show np≠3 by omega),Function.update_of_ne (show up≠3 by omega),
      Function.update_of_ne ns.1,Function.update_of_ne us.1,Function.update_of_ne us.2.1,rows,cols,ptr]
  have ci(k:ℕ)(hi:3<k)(skip:k∉[187180,187181,187182]):c.indices k=a.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    simp [c,transposePorts,run,applyAssignment,value,destination,Function.update_of_ne skip.1,Function.update_of_ne skip.2.1,
      Function.update_of_ne skip.2.2,Function.update_of_ne (show k≠3 by omega)]
  have cf:c.indices 31=a.indices 31:=ci _ (by decide) (by decide)
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  obtain ⟨v,b,go,halt,time,out,top,words,frame,ix,rr⟩:=transpose_at_front m n src c rfl P.1 P.2.1 P.2.2 (by rw [cf,Nat.mul_assoc];exact live)
  let h:={b with pc:=0}
  let f:=run (markPort dst 187183) h
  obtain ⟨endRun,hf,_⟩:=program_correct (markPort dst 187183) h rfl
  have fm:f.memory=b.memory:=run_memory _ _
  have o:f.indices dst=a.indices 31+2*n:=by simp [f,h,markPort,run,applyAssignment,value,destination,out,cf]
  have fi(k:ℕ)(hi:3<k)(ne:k≠dst):f.indices k=b.indices k:=by
    simp [f,h,markPort,run,applyAssignment,value,destination,Function.update_of_ne ne,Function.update_of_ne (show k≠3 by omega)]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp (execute_sequence _ _ _ _ _ _ _ go halt endRun),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,o,?_,?_,?_,?_,?_⟩
  · change 4+1+(v+1+2)≤_;omega
  · change f.indices 31=_;rw [fi _ (by decide) (Ne.symm safe),top,cf,Nat.mul_assoc]
  · change rawMatrix f.memory (f.indices dst) n m=_;rw [fm,o,←cf]
    ext j i;have cell:=words i.val i.isLt j.val j.isLt
    simpa [rawMatrix,Matrix.transpose_apply,Nat.mul_comm,cm] using cell
  · intro x hx;change f.memory x=_;rw [fm];exact (frame x (cf.symm ▸ hx)).trans (congrFun cm x)
  · intro k hi skip;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact (fi _ (by omega) skip.2.2.2.2).trans ((ix k hi skip.2.2.2.1).trans (ci k (by omega) (by simp [skip.1,skip.2.1,skip.2.2.1])))
  · intro k hi;exact (congrFun (run_reals (markPort dst 187183) h) k).trans ((rr k hi).trans (congrFun cr k))
end NLARootBatch.ExactHead
end
