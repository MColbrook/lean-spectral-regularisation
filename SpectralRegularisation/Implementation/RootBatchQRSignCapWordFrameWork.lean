module

public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsRelocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootBatch.Log
theorem SignPhaseWords.set_frontier {p:Parameters} {X W:CMatrix p.n} {a sig:MachineState} {raw nom:Bool→ℕ}
    (h:SignPhaseWords p X W a sig raw nom) :
    SignPhaseWords p X W (termCapState {a with pc:=0}) sig raw nom:=by
  let c:={a with pc:=0};let f:=termCapState c
  obtain ⟨_,_,_,me,rg,ix⟩:=set_phase_frontier c rfl
  have mem : f.memory=a.memory:=me
  have reg : f.registers=a.registers:=rg
  have q (k : ℕ) (h₁:k≠179078) (h₂:k≠131150) : f.indices k=a.indices k:=ix k h₁ h₂
  have qa:=q 130803 (by decide) (by decide);have qb:=q 130804 (by decide) (by decide)
  have qu:=q 130805 (by decide) (by decide);have qv:=q 130806 (by decide) (by decide);have top:=q 31 (by decide) (by decide)
  have term : inputTerm p.n f=inputTerm p.n a:=by simp only [inputTerm,qa,qb,qu,qv,reg,mem]
  change SignPhaseWords _ _ _ f _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;rw [mem,q 131166 (by decide) (by decide)];exact h.raw_v i hi
  · rw [mem,q 131167 (by decide) (by decide)];exact h.scale_v
  · intro i;rw [qu,mem];exact h.u i
  · intro i;rw [qv,mem];exact h.v i
  · exact ⟨by rw [qa,top];exact h.span.a,by rw [qb,top];exact h.span.b,by rw [qu,top];exact h.span.u,by rw [qv,top];exact h.span.v⟩
  · rw [term];exact h.left_error
  · rw [term];exact h.right_error
  · rw [term];exact h.left_size
  · rw [term];exact h.right_size
  · intro T bound;obtain ⟨ra,rb,ru,rv⟩:=h.apart T bound
    exact ⟨by rwa [qa],by rwa [qb],by rwa [qu],by rwa [qv]⟩
end NLARootBatch.Packed
end
