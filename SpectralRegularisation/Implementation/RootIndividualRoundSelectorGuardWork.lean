module

public import SpectralRegularisation.Implementation.RootGuardSelectorParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootSelectorParameters
open DeterministicSpectralRegularisation NLARootPrivateRegisters NLABalancedRecoveryStageSequence

/-- Preserve unused low real registers across the selector guard, in addition to the controls preserved by guarded_run. -/
theorem guarded_run_reals (p : Program) (s b : MachineState) (t : ℕ)
    (ex : execute p t {s with pc:=0}=some b) (hh : Halted p b) :
    ∃ f,execute (guarded p) (5+1+t+1+4) {s with pc:=0}=some f ∧ Halted (guarded p) f ∧
      f.memory=b.memory ∧ f.registers 114000=s.registers 114000 ∧ f.registers 114001=s.registers 114001 ∧
      f.indices 114004=s.indices 114004 ∧ f.indices 107800=s.indices 107800 ∧
      (∀ i≤140000,i≠114004 → i≠107800 → f.indices i=b.indices i) ∧
      ∀ i≤140000,i≠114000 → i≠114001 → f.registers i=b.registers i := by
  let k:=bound p
  have hk : 140000<k:=by unfold k bound;omega
  let a:=saved k s
  let c:=overlay k a b
  have e:=execute_overlay p t {s with pc:=0} a
  rw [ex,Option.map_some,start_overlay] at e
  have hc : Halted p c:=hh
  obtain ⟨es,hs⟩:=save_exec k hk s
  have one:=execute_sequence _ _ _ _ _ _ _ es hs e
  have oneH:=halted_sequence (saveCode k) p c hc
  let mid:=relocateState (saveCode k).length c
  obtain ⟨er,hr⟩:=restore_exec k hk mid
  have two:=execute_sequence _ _ _ _ _ _ _ one oneH er
  have twoH:=halted_sequence (sequenceProgram (saveCode k) p) (restoreCode k) _ hr
  refine ⟨_,two,twoH,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · intro i hi h1 h2
    have low : i<k:=by omega
    simp [relocateState,restored,mid,c,overlay,merge,Function.update_apply,low,h1,h2]
  · intro i hi h1 h2
    have low : i<k:=by omega
    simp [relocateState,restored,mid,c,overlay,merge,Function.update_apply,low,h1,h2]

end NLARootSelectorParameters
end
