module

public import SpectralRegularisation.Implementation.RootBatchPenaltyHistoryLoopWork
public import SpectralRegularisation.Implementation.RootBatchRoutePhaseCoefficientsWork

@[expose] public section

/-! Scale the exact history sum and publish the complex coefficient
to the saved bank read by the executed characteristic-pair/phase caller. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Log NLABalancedRecoveryStageSequence NLARootLocalStagePotential

def pub : Program := [.mul 131140 131144 131120 1,.add 131140 131142 131140 2,
  .mul 131141 131144 131121 3,.add 131141 131143 131141 4,.halt]
def written (s : MachineState) : MachineState :=
  let x:=s.registers 131144*s.registers 131120
  let y:=s.registers 131144*s.registers 131121
  {s with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update s.registers
    131140 x) 131140 (s.registers 131142+x)) 131141 y) 131141 (s.registers 131143+y)}
def publishedHistory := sequenceProgram historyCode pub
def baseValue (s : MachineState) : ℂ := ⟨s.registers 131142,s.registers 131143⟩
def published (s : MachineState) : ℂ := ⟨s.registers 131140,s.registers 131141⟩

theorem computed_coefficient (p : Parameters) (E : CMatrix p.n) (a : MachineState) (pc : a.pc=0)
    (n : a.indices 131100=p.n) (base k : ℕ) (ptr : a.indices 131110=base) (len : a.indices 131119=k)
    (first : a.indices 131111=0) (stride : a.indices 131114=6*a.indices 131100+2) (zero : csum a=0)
    (weight : a.registers 131144=2*nu p*p.radius) :
    let u:=atReal p.n (a.indices 131112) a
    let v:=atReal p.n (a.indices 131113) a
    ∃ t f,execute publishedHistory t a=some f ∧ Halted publishedHistory f ∧
      t≤k*(16*p.n+37)+6 ∧ f.memory=a.memory ∧
      ‖published f-coefficient p (proxyMatrix E base k a.memory) (realDirection u v)‖=
        ‖baseValue a-coefficient p E (realDirection u v)‖ ∧
      (∀ i,(i<131102 ∨ i=131112 ∨ i=131113 ∨ i=131114 ∨ 131118 ≤ i) → f.indices i=a.indices i) ∧
      (∀ i,(i<131101 ∨ 131122 ≤ i) → i≠131140 → i≠131141 → f.registers i=a.registers i) := by
  obtain ⟨t,g,ex,h,c,acc,mem,ix,reg⟩:=pending_history a pc first stride
  let b:={g with pc:=0}
  have ee : execute pub 4 b=some (written b):=by simp [execute,step,pub,written,b]
  have hh : Halted pub (written b):=rfl
  have full:=execute_sequence historyCode pub a g (written b) t 4 ex h ee
  have hn:=halted_sequence historyCode pub (written b) hh
  have wr : published (written b)=baseValue a+(a.registers 131144:ℂ)*csum g:=by
    apply Complex.ext <;> simp [published,written,b,baseValue,csum,reg 131142 (by decide),reg 131143 (by decide),reg 131144 (by decide)]
  rw [zero,zero_add] at acc
  rw [weight,acc,historyContribution,n,ptr,len] at wr
  rw [n,len] at c
  refine ⟨_,_,full,hn,by omega,mem,?_,ix,?_⟩
  · change ‖published (written b)-_‖=_
    rw [wr]
    exact exact_pending_error p E base k a.memory _ _ _
  · intro i hi lo up;change (written b).registers i=a.registers i
    simpa [written,b,lo,up] using reg i hi

end NLARootBatch.Proxy
end
