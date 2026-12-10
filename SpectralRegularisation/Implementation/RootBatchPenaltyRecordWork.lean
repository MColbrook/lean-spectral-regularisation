module

public import SpectralRegularisation.Implementation.RootBatchPenaltyRecordDotsWork

@[expose] public section

/-! Address one previously accepted record and add its conjugated
scalar times the two real dot products to the physical accumulator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log

def locate : Program := [
  .indexLiteral 131108 0 1,.indexLiteral 131109 2 2,
  .indexMul 131115 131100 131109 3,.indexAdd 131116 131115 131115 4,
  .indexAdd 131117 131110 131109 5,.indexAdd 131102 131117 131116 6,
  .indexAdd 131103 131112 131108 7,.halt]
def located (s : MachineState) : MachineState :=
  let n:=s.indices 131100
  let T:=s.indices 131110
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 131108 0) 131109 2) 131115 (n*2)) 131116 (n*2+n*2)) 131117 (T+2))
      131102 (T+2+(n*2+n*2))) 131103 (s.indices 131112)}

def accumulate : Program := [
  .mul 131115 131111 131101 1,.indexLiteral 131108 1 2,.indexAdd 131109 131110 131108 3,
  .read 131116 131110 4,.read 131117 131109 5,.mul 131116 131116 131115 6,.mul 131117 131117 131115 7,
  .add 131120 131120 131116 8,.sub 131121 131121 131117 9,
  .indexAdd 131110 131110 131114 10,.indexAdd 131111 131111 131108 11,.halt]
def accumulated (s : MachineState) : MachineState :=
  let T:=s.indices 131110
  let a:=s.memory T
  let b:=s.memory (T+1)
  let c:=s.registers 131111*s.registers 131101
  {s with
    pc := 11
    indices := Function.update (Function.update (Function.update (Function.update s.indices 131108 1)
      131109 (T+1)) 131110 (T+s.indices 131114)) 131111 (s.indices 131111+1)
    registers := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.registers 131115 c) 131116 a) 131117 b) 131116 (a*c)) 131117 (b*c))
      131120 (s.registers 131120+a*c)) 131121 (s.registers 131121-b*c)}
def recordCode := sequenceProgram locate (sequenceProgram twoDots accumulate)
def csum (s : MachineState) : ℂ := ⟨s.registers 131120,s.registers 131121⟩
def atReal (n p : ℕ) (s : MachineState) : Fin n→ℝ := fun i=>s.memory (p+i.val)

theorem one_pending (s : MachineState) (pc : s.pc=0) :
    let n:=s.indices 131100
    let T:=s.indices 131110
    let u:=atReal n (s.indices 131112) s
    let v:=atReal n (s.indices 131113) s
    ∃ (t : ℕ) (f : MachineState),execute recordCode t s=some f ∧ Halted recordCode f ∧ t≤16*n+35 ∧
      csum f=csum s+pairTerm (storedTerm n T s.memory) u v ∧
      f.indices 131110=T+s.indices 131114 ∧ f.indices 131111=s.indices 131111+1 ∧
      f.memory=s.memory ∧
      (∀ i,(i<131102 ∨ i=131112 ∨ i=131113 ∨ i=131114 ∨ 131118 ≤ i) → f.indices i=s.indices i) ∧
      (∀ i,(i<131101 ∨ 131122 ≤ i) → f.registers i=s.registers i) := by
  let n:=s.indices 131100
  let T:=s.indices 131110
  let a:={located s with pc:=0}
  have ea : execute locate 7 s=some (located s):=by simp [execute,step,locate,located,pc]
  have ha : Halted locate (located s):=rfl
  have an : a.indices 131100=n:=by simp [a,located,n]
  obtain ⟨t,mid,eb,hb,clk,lu,rv,mem,ix,reg⟩:=real_pair a rfl
  let w:={mid with pc:=0}
  have ec : execute accumulate 11 w=some (accumulated w):=by simp [execute,step,accumulate,accumulated,w]
  have hc : Halted accumulate (accumulated w):=rfl
  have sub:=execute_sequence twoDots accumulate a mid (accumulated w) t 11 eb hb ec
  have subH:=halted_sequence twoDots accumulate _ hc
  have all:=execute_sequence locate (sequenceProgram twoDots accumulate) s (located s) _ 7 (t+1+11) ea ha sub
  have endH:=halted_sequence locate (sequenceProgram twoDots accumulate) _ subH
  have wt : w.indices 131110=T:=by simpa [w,a,located,T] using ix 131110 (by decide)
  have ws : w.indices 131114=s.indices 131114:=by simpa [w,a,located] using ix 131114 (by decide)
  have wj : w.indices 131111=s.indices 131111:=by simpa [w,a,located] using ix 131111 (by decide)
  have al : a.indices 131102=T+2+4*n:=by simp [a,located,T,n];omega
  have ar : a.indices 131103=s.indices 131112:=by simp [a,located]
  have av : a.indices 131113=s.indices 131113:=by simp [a,located]
  have u : w.registers 131111=rdot (storedTerm n T s.memory).u0 (atReal n (s.indices 131112) s):=by
    simp only [dots,an,al,ar] at lu
    rw [Finset.sum_range] at lu
    exact lu
  have v : w.registers 131101=rdot (atReal n (s.indices 131113) s) (storedTerm n T s.memory).v0:=by
    rw [an,al,av,show T+2+4*n+n=T+2+5*n by omega,Finset.sum_range] at rv
    exact rv.trans (Finset.sum_congr rfl (fun i _=>mul_comm _ _))
  refine ⟨_,_,all,endH,by rw [an] at clk;omega,?_,?_,?_,mem,?_,?_⟩
  · have oldR : w.registers 131120=s.registers 131120:=reg 131120 (by decide)
    have oldI : w.registers 131121=s.registers 131121:=reg 131121 (by decide)
    change (⟨w.registers 131120+w.memory (w.indices 131110)*(w.registers 131111*w.registers 131101),
      w.registers 131121-w.memory (w.indices 131110+1)*(w.registers 131111*w.registers 131101)⟩:ℂ)=_
    rw [wt,show w.memory=s.memory from mem,u,v,oldR,oldI]
    apply Complex.ext <;> simp [csum,pairTerm,storedTerm,n,T,Complex.mul_re,Complex.mul_im] <;> ring
  · change (accumulated w).indices 131110=_
    simp [accumulated,wt,ws,T]
  · change (accumulated w).indices 131111=_
    simp [accumulated,wj]
  · intro i hi
    change (accumulated w).indices i=s.indices i
    have clean : w.indices i=a.indices i:=ix i (by omega)
    simp [accumulated,clean,a,located,show i≠131102 by omega,show i≠131103 by omega,show i≠131108 by omega,
      show i≠131109 by omega,show i≠131110 by omega,show i≠131111 by omega,show i≠131115 by omega,
      show i≠131116 by omega,show i≠131117 by omega]
  · intro i hi
    change (accumulated w).registers i=s.registers i
    have clean : w.registers i=a.registers i:=reg i (by omega)
    simp [accumulated,clean,a,located,show i≠131115 by omega,show i≠131116 by omega,show i≠131117 by omega,
      show i≠131120 by omega,show i≠131121 by omega]

end NLARootBatch.Proxy
end
