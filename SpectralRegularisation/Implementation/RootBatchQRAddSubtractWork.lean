module

public import SpectralRegularisation.Implementation.RootBatchQRPhysicalProductWork
public import SpectralRegularisation.Implementation.RealWordAddWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient
def qrLinearArgs : List Assignment := [.literal 178099 0,.literal 178098 2,.mul 0 178090 178098,
  .add 15 178091 178099,.add 16 178092 178099,.add 17 31 178099,.add 31 31 0]
def qrLinearTail (plus : Bool) := if plus then NLARealWordAdd.addProgram else NLARealWordSubtract.subtractProgram
def qrLinear (plus : Bool) := sequenceProgram (program qrLinearArgs) (qrLinearTail plus)
theorem qr_linear (plus : Bool) (a : MachineState) (pc : a.pc=0) (N : ℕ) (dim : a.indices 178090=N)
    (lp : a.indices 178091+2*N≤a.indices 31) (rp : a.indices 178092+2*N≤a.indices 31) :
    ∃ t f,execute (qrLinear plus) t a=some f ∧ Halted (qrLinear plus) f ∧ t≤18*N+15 ∧
      qrWords f (a.indices 31) N=(if plus then qrWords a (a.indices 178091) N+qrWords a (a.indices 178092) N
        else qrWords a (a.indices 178091) N-qrWords a (a.indices 178092) N) ∧
      f.indices 31=a.indices 31+2*N ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,178100≤k → f.indices k=a.indices k) ∧ ∀ k,3≤k → f.registers k=a.registers k:=by
  obtain ⟨e,h,_⟩:=program_correct qrLinearArgs a pc
  let c:={run qrLinearArgs a with pc:=0}
  have cfg : c.indices 0=2*N ∧ c.indices 15=a.indices 178091 ∧ c.indices 16=a.indices 178092 ∧
      c.indices 17=a.indices 31 ∧ c.indices 31=a.indices 31+2*N:=by
    simp [c,qrLinearArgs,run,applyAssignment,destination,value,dim,Nat.mul_comm]
  have mem : c.memory=a.memory:=run_memory _ _
  have go : ∃ t f,execute (qrLinearTail plus) t c=some f ∧ Halted (qrLinearTail plus) f ∧
      t≤9*(2*N)+7 ∧ (∀ i<2*N,f.memory (a.indices 31+i)=
        (if plus then a.memory (a.indices 178091+i)+a.memory (a.indices 178092+i)
        else a.memory (a.indices 178091+i)-a.memory (a.indices 178092+i))) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,7≤k → f.indices k=c.indices k) ∧
      ∀ k,3≤k → f.registers k=c.registers k:=by
    rcases cfg with ⟨n,l,r,o,top⟩
    cases plus
    · obtain ⟨t,f,go,hh,_,ct,vals,old,_,ix,re⟩:=NLARealWordSubtract.subtractProgram_correct _ _ _ _ c rfl n l r o (Or.inr lp) (Or.inr rp)
      exact ⟨_,_,go,hh,ct,fun i hi=>by simpa [mem] using vals i hi,fun x hx=>(old x (Or.inl hx)).trans (congrFun mem x),ix,re⟩
    · obtain ⟨t,f,go,hh,_,ct,vals,old,_,ix,re⟩:=NLARealWordAdd.addProgram_correct _ _ _ _ c rfl n l r o (Or.inr lp) (Or.inr rp)
      exact ⟨_,_,go,hh,ct,fun i hi=>by simpa [mem] using vals i hi,fun x hx=>(old x (Or.inl hx)).trans (congrFun mem x),ix,re⟩
  obtain ⟨t,f,ex,hh,ct,words,old,ix,re⟩:=go
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h ex,halted_sequence _ _ _ hh,?_,?_,(ix _ (by decide)).trans cfg.2.2.2.2,old,?_,?_⟩
  · change 7+1+t≤_;omega
  · change qrWords f _ _=_
    ext i
    have w0:=words (2*i.val) (by omega);have w1:=words (2*i.val+1) (by omega)
    cases plus
    · apply Complex.ext
      · change f.memory _=a.memory _-a.memory _;simpa using w0
      · change f.memory (a.indices 31+2*i.val+1)=a.memory (a.indices 178091+2*i.val+1)-a.memory (a.indices 178092+2*i.val+1);simpa [Nat.add_assoc] using w1
    · apply Complex.ext
      · change f.memory _=a.memory _+a.memory _;simpa using w0
      · change f.memory (a.indices 31+2*i.val+1)=a.memory (a.indices 178091+2*i.val+1)+a.memory (a.indices 178092+2*i.val+1);simpa [Nat.add_assoc] using w1
  · intro k hk;change f.indices k=a.indices k;rw [ix _ (by omega)]
    have q0 : k≠0:=by omega
    have q1 : k≠15:=by omega
    have q2 : k≠16:=by omega
    have q3 : k≠17:=by omega
    have q4 : k≠31:=by omega
    have q5 : k≠178098:=by omega
    have q6 : k≠178099:=by omega
    simp [c,qrLinearArgs,run,applyAssignment,destination,value,Function.update_of_ne q0,Function.update_of_ne q1,Function.update_of_ne q2,Function.update_of_ne q3,Function.update_of_ne q4,Function.update_of_ne q5,Function.update_of_ne q6]
  · intro k hk;exact (re k hk).trans (congrFun (run_reals qrLinearArgs a) k)
end NLARootBatch.Packed
end
