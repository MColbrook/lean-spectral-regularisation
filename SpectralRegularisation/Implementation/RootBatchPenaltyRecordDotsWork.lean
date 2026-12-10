module

public import SpectralRegularisation.Implementation.RootBatchPenaltyRealDotWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyHistoryWork

@[expose] public section

/-! Two ordinary dot products for one real sign record. The first
result is saved while the second pair of contiguous vectors is
selected with charged pointer operations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log

def between : Program := [
  .indexLiteral 131108 0 1,.indexAdd 131102 131102 131100 2,.indexAdd 131103 131113 131108 3,
  .literal 131110 0 4,.add 131111 131101 131110 5,.halt]
def second (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update s.indices 131108 0)
      131102 (s.indices 131102+s.indices 131100)) 131103 (s.indices 131113)
    registers := Function.update (Function.update s.registers 131110 0) 131111 (s.registers 131101)}
def twoDots := sequenceProgram dotCode (sequenceProgram between dotCode)

theorem real_pair (s : MachineState) (pc : s.pc=0) :
    ∃ (t : ℕ) (f : MachineState),execute twoDots t s=some f ∧ Halted twoDots f ∧ t=16*s.indices 131100+15 ∧
      f.registers 131111=dots s (s.indices 131100) ∧
      f.registers 131101=∑ i∈Finset.range (s.indices 131100),
        s.memory (s.indices 131102+s.indices 131100+i)*s.memory (s.indices 131113+i) ∧
      f.memory=s.memory ∧
      (∀ i,(i<131102 ∨ 131109 ≤ i) → f.indices i=s.indices i) ∧
      (∀ i,(i<131101 ∨ 131112 ≤ i) → f.registers i=s.registers i) := by
  obtain ⟨mid,ea,ha,va,ma,ia,ra⟩:=real_dot s pc
  let m:={mid with pc:=0}
  let b:={second m with pc:=0}
  have eb : execute between 5 m=some (second m):=by simp [execute,step,between,second,m]
  have hb : Halted between (second m):=rfl
  have bn : b.indices 131100=s.indices 131100:=by simpa [b,second,m] using ia 131100 (by decide)
  have bu : b.indices 131102=s.indices 131102+s.indices 131100:=by
    simp [b,second,m,ia 131102 (by decide),ia 131100 (by decide)]
  have bv : b.indices 131103=s.indices 131113:=by simpa [b,second,m] using ia 131113 (by decide)
  obtain ⟨last,ec,hc,vc,mc,ic,rc⟩:=real_dot b rfl
  have sub:=execute_sequence between dotCode m (second m) last 5 _ eb hb ec
  have done:=halted_sequence between dotCode last hc
  have all:=execute_sequence dotCode (sequenceProgram between dotCode) s mid _ _ _ ea ha sub
  have halt:=halted_sequence dotCode (sequenceProgram between dotCode) _ done
  refine ⟨_,_,all,halt,by rw [bn];omega,?_,?_,mc.trans ma,?_,?_⟩
  · change last.registers 131111=_
    rw [rc 131111 (by decide)];simpa [b,second,m] using va
  · change last.registers 131101=_
    rw [vc];simp only [dots,bn,bu,bv,show b.memory=s.memory from ma]
  · intro i hi
    change last.indices i=s.indices i
    rw [ic i (by omega)]
    simpa [b,second,m,show i≠131102 by omega,show i≠131103 by omega,show i≠131108 by omega] using ia i (by omega)
  · intro i hi
    change last.registers i=s.registers i
    rw [rc i (by omega)]
    simpa [b,second,m,show i≠131110 by omega,show i≠131111 by omega] using ra i (by omega)

end NLARootBatch.Proxy
end
