module

public import SpectralRegularisation.Implementation.RootBatchQRSignGatherAllRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode
def identityLabelBody : Program:=[.indexAdd 184236 184230 184230 1,.indexAdd 184236 184231 184236 2,
  .indexToReal 184236 184230 3,.write 184236 184236 4,.indexAdd 184236 184236 184232 5,
  .literal 184236 0 6,.write 184236 184236 7,.halt]
def identityLabelLoop:=code 184230 177003 184232 identityLabelBody
def identityLabelState (a:MachineState):MachineState:=
  let q:=a.indices 184231+2*a.indices 184230
  {a with
    pc:=7
    indices:=Function.update a.indices 184236 (q+a.indices 184232)
    registers:=Function.update a.registers 184236 0
    memory:=Function.update (Function.update a.memory q (a.indices 184230:ℝ)) (q+a.indices 184232) 0}
theorem write_identity_label (a:MachineState) (pc:a.pc=0):
    execute identityLabelBody 7 a=some (identityLabelState a) ∧ Halted identityLabelBody (identityLabelState a):=by
  refine ⟨?_,rfl⟩
  simp [execute,step,identityLabelBody,identityLabelState,pc,two_mul,Function.update_apply]
structure IdentityLabelPrefix (a s:MachineState) (j:ℕ):Prop where
  base:s.indices 184231=a.indices 184231
  table:∀ k<j,NLAPolynomialDegree.readComplex s.memory (a.indices 184231) k=(k:ℝ)
  frame:∀ x,x<a.indices 184231 ∨ a.indices 184231+2*j≤x → s.memory x=a.memory x
theorem next_identity_label {a s:MachineState} {i n:ℕ} (ix:s.indices 184230=i) (num:s.indices 177003=n)
    (one:s.indices 184232=1) (cur:IdentityLabelPrefix a s i):
    ∃ t f,execute identityLabelLoop t {s with pc:=1}=some f ∧ i*9+t+2≤(i+1)*9 ∧
      identityLabelLoop[f.pc]?=some (.indexAdd 184230 184230 184232 0) ∧ f.indices 184230=i ∧ f.indices 177003=n ∧
      f.indices 184232=1 ∧ IdentityLabelPrefix a (countedLoopBump f 184230 184232 0) (i+1):=by
  let c:={s with pc:=0}
  obtain ⟨go,hh⟩:=write_identity_label c rfl
  obtain ⟨run,stop⟩:=kernel_execute 184230 177003 184232 identityLabelBody {s with pc:=1} (identityLabelState c) rfl 7 go hh
  let b:=a.indices 184231
  let q:=b+2*i
  have address:c.indices 184231+2*c.indices 184230=q:=by dsimp [c,q,b];rw [cur.base,ix]
  have jx:c.indices 184230=i:=ix
  have unit:c.indices 184232=1:=one
  refine ⟨_,_,run,by omega,stop,?_,?_,?_,?_⟩
  · simpa [identityLabelState,c,relocateState] using ix
  · simpa [identityLabelState,c,relocateState] using num
  · simpa [identityLabelState,c,relocateState] using one
  · refine ⟨?_,?_,?_⟩
    · simpa [countedLoopBump,identityLabelState,c,relocateState] using cur.base
    · intro k hk
      change NLAPolynomialDegree.readComplex (Function.update (Function.update c.memory _ _) _ _) _ k=_
      rw [address,unit,jx]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with eq|prior
      · subst k;apply Complex.ext <;> simp [q,b,NLAPolynomialDegree.readComplex]
      · have low:b+2*k+1<q:=by dsimp [q];omega
        apply Eq.trans _ (cur.table k prior)
        apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> repeat rw [Function.update_of_ne (by dsimp [b,q] at low ⊢;omega)]
    · intro x away
      change Function.update (Function.update c.memory _ _) _ _ x=_
      rw [address,unit,jx,Function.update_of_ne (by dsimp [q,b];omega),Function.update_of_ne (by dsimp [q,b];omega)]
      exact cur.frame x (by omega)
end NLARootBatch.Gather
end
