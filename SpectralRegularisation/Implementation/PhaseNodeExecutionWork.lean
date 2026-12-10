module

public import SpectralRegularisation.Implementation.PhaseNodeCallsWork
public import SpectralRegularisation.Implementation.PhaseNodeTestWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeExecution
open DeterministicSpectralRegularisation NLAPhaseNodeProgram NLAPhaseNodeTarget
open NLAPhaseNodeCalls NLAPhaseNodeTest NLAPhaseNodeSquaredAlgebra
open NLAPhaseNearestNodeAlgebra NLAScalarNodeAvoidance

def smallState (s : MachineState) : MachineState :=
  {s with pc:=79,indices:=Function.update (Function.update s.indices 1 0) 37001 0}

theorem small_tail_execute (s : MachineState) (hpc : s.pc=77) :
    execute nodeProgram 2 s=some (smallState s) := by
  simp [execute,step,nodeProgram,embedProgram,front,mappedNearest,tailCode,targetProgram,
    NLAPhaseNearestInteger.nearestProgram_length,hpc,smallState]

theorem nodeProgram_correct (M : ℕ) (D : ℝ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (a b : ℂ) (s : MachineState) (hpc : s.pc=0) (hM : s.indices 37000=M)
    (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im) (hWord : s.registers 31=D) :
    ∃ ticks final q,execute nodeProgram ticks s=some final ∧ Halted nodeProgram final ∧
      final.pc=79 ∧ ticks≤11*Nat.clog 2 (M+1)+62 ∧ final.indices 1=q ∧ q≤M ∧
      final.indices 37001≤1 ∧
      (∀ j : ℕ, j≤M → (j≠q ∨ final.indices 37001=0) →
        trialThreshold D a≤‖trialValue D j a b‖) ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → i≠37001 → final.indices i=s.indices i) ∧
      (∀ r : ℕ, 27 ≤ r → final.registers r=s.registers r) := by
  have hDpos : 0<D := by linarith
  have hfront:=front_execute a b s hpc haR haI hbR hbI
  by_cases hLarge : squaredModulus a<4*squaredModulus b
  · let u:=frontState 9 s a b
    have hu : execute nodeProgram 9 s=some u := by
      simpa only [if_pos hLarge] using hfront
    have uframe:= (frontState_fields 9 s a b).2.2.2.2.2
    have u27 : u.registers 27=a.re := (uframe 27 (by omega)).trans haR
    have u28 : u.registers 28=a.im := (uframe 28 (by omega)).trans haI
    have u29 : u.registers 29=b.re := (uframe 29 (by omega)).trans hbR
    have u30 : u.registers 30=b.im := (uframe 30 (by omega)).trans hbI
    have u31 : u.registers 31=D := (uframe 31 (by omega)).trans hWord
    have hb : b≠0 := large_b_ne_zero a b (large_branch a b hLarge)
    obtain ⟨v,hv,hpv,hiv,hmv,htarget,hna,hnb,vframe⟩:=
      target_call a b D u rfl u27 u28 u29 u30 u31 hb
    have vM : v.indices 37000=M := by simpa only [hiv,u,frontState] using hM
    obtain ⟨t,w,q,hw,hpw,ht,hq,hqM,hnear,hmw,iw,wframe⟩:=
      nearest_call M (nodeTarget D a b) v hpv vM htarget
    have v27 : v.registers 27=a.re := (vframe 27 (by omega)).trans u27
    have v28 : v.registers 28=a.im := (vframe 28 (by omega)).trans u28
    have v29 : v.registers 29=b.re := (vframe 29 (by omega)).trans u29
    have v30 : v.registers 30=b.im := (vframe 30 (by omega)).trans u30
    have v31 : v.registers 31=D := (vframe 31 (by omega)).trans u31
    have w27 : w.registers 27=a.re := (wframe 27 (by omega)).trans v27
    have w28 : w.registers 28=a.im := (wframe 28 (by omega)).trans v28
    have w29 : w.registers 29=b.re := (wframe 29 (by omega)).trans v29
    have w30 : w.registers 30=b.im := (wframe 30 (by omega)).trans v30
    have w31 : w.registers 31=D := (wframe 31 (by omega)).trans v31
    have wnorm : w.registers 23=squaredModulus a := (wframe 23 (by omega)).trans hna
    have heTest:=test_execute D hDpos q a b w hpw hq w27 w28 w29 w30 w31 wnorm
    have outputs:=testState_output D q a b w
    refine ⟨9+14+t+17,testState w D q a b,q,?_,nodeProgram_halted _ outputs.1,
      outputs.1,by omega,?_,hqM,?_,?_,?_,?_,?_⟩
    · rw [execute_add,execute_add,execute_add,hu,Option.bind_some,hv,Option.bind_some,hw,Option.bind_some]
      exact heTest
    · exact outputs.2.2.1.trans hq
    · rw [outputs.2.1]
      exact computedFlag_le_one D q a b
    · intro j hj hNot
      have hNot' : j≠q ∨ trialThreshold D a≤‖trialValue D q a b‖ := by
        rcases hNot with hne|hzero
        · exact Or.inl hne
        · apply Or.inr
          apply (computedFlag_zero_iff D hDpos q a b).mp
          simpa only [outputs.2.1] using hzero
      exact unexcluded_passes D M hD hSpacing a b q j hj hnear hNot'
    · exact outputs.2.2.2.1.trans (hmw.trans hmv)
    · intro i hi hNot
      have h:=outputs.2.2.2.2.1 i hNot
      simpa only [h,iw i hi,hiv,u,frontState] using (rfl : s.indices i=s.indices i)
    · intro r hr
      exact (outputs.2.2.2.2.2 r hr).trans ((wframe r (by omega)).trans ((vframe r hr).trans (uframe r hr)))
  · let u:=frontState 77 s a b
    have hu : execute nodeProgram 9 s=some u := by
      simpa only [if_neg hLarge] using hfront
    have he:=small_tail_execute u rfl
    have hbSmall : ‖b‖≤‖a‖/2 := small_branch a b hLarge
    refine ⟨11,smallState u,0,?_,nodeProgram_halted _ rfl,rfl,by omega,?_,by omega,?_,?_,rfl,?_,?_⟩
    · change execute nodeProgram (9+2) s=some _
      rw [execute_add,hu,Option.bind_some]
      exact he
    · simp [smallState]
    · simp [smallState]
    · intro j hj hNot
      exact small_b_all_trials_pass D M j hD hSpacing hj a b hbSmall
    · intro i hi hNot
      simp [smallState,u,frontState,Function.update_of_ne hNot,Function.update_of_ne (by omega : i≠1)]
    · intro r hr
      exact (frontState_fields 77 s a b).2.2.2.2.2 r hr

end NLAPhaseNodeExecution
