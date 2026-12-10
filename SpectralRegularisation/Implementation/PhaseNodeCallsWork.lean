module

public import SpectralRegularisation.Implementation.PhaseNodeProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeCalls
open DeterministicSpectralRegularisation NLAPhaseNodeProgram NLAPhaseNodeTarget
open NLAPhaseNearestInteger NLAPhaseNearestIntegerCaller NLAPhaseNearestNodeAlgebra

theorem frontState_fields (pc : ℕ) (s : MachineState) (a b : ℂ) :
    (frontState pc s a b).pc=pc ∧ (frontState pc s a b).indices=s.indices ∧
      (frontState pc s a b).memory=s.memory ∧
      (frontState pc s a b).registers 23=squaredModulus a ∧
      (frontState pc s a b).registers 24=squaredModulus b ∧
      (∀ r : ℕ, 27≤r → (frontState pc s a b).registers r=s.registers r) := by
  refine ⟨rfl,rfl,rfl,by simp [frontState],by simp [frontState],?_⟩
  intro r hr
  simp [frontState,Function.update_of_ne (by omega : r≠23),
    Function.update_of_ne (by omega : r≠24),Function.update_of_ne (by omega : r≠25),
    Function.update_of_ne (by omega : r≠26)]

theorem target_return_jump (s : MachineState) (hpc : s.pc=22) :
    execute nodeProgram 1 s=some {s with pc:=23} := by
  simp [execute,step,nodeProgram,embedProgram,relocateInstruction,front,targetProgram,targetReturn,hpc]

theorem nearest_return_jump (s : MachineState) (hStop : nodeProgram[s.pc]?=some nearestReturn) :
    execute nodeProgram 1 s=some {s with pc:=59} := by
  simp [execute,step,hStop,nearestReturn]

theorem target_call (a b : ℂ) (D : ℝ) (s : MachineState)
    (hpc : s.pc=9) (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im)
    (hD : s.registers 31=D) (hb : b≠0) :
    ∃ final,execute nodeProgram 14 s=some final ∧ final.pc=23 ∧
      final.indices=s.indices ∧ final.memory=s.memory ∧
      final.registers 20=nodeTarget D a b ∧
      final.registers 23=squaredModulus a ∧ final.registers 24=squaredModulus b ∧
      (∀ r : ℕ, 27≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨f,he,hh,hpf,ht,hna,hnb,hi,hm,hr⟩:=
    targetProgram_correct a b D initial rfl haR haI hbR hbI hD hb
  have hstart : relocateState front.length initial=s := by
    cases s
    simp_all only [initial,relocateState,front_length,Nat.add_zero]
  have hstart9 : relocateState 9 initial=s := hstart
  have hcall : execute nodeProgram 13 s=some (relocateState 9 f) := by
    have h:=embedProgram_execute front targetProgram (mappedNearest++tailCode) targetReturn 13 initial f he
    change execute nodeProgram 13 (relocateState front.length initial)=some (relocateState front.length f) at h
    simpa only [front_length,hstart9] using h
  have hp : (relocateState 9 f).pc=22 := by simp [relocateState,hpf]
  refine ⟨{relocateState 9 f with pc:=23},?_,rfl,hi,hm,ht,hna,hnb,?_⟩
  · change execute nodeProgram (13+1) s=some _
    rw [execute_add,hcall,Option.bind_some]
    exact target_return_jump (relocateState 9 f) hp
  · intro r h27
    exact hr r (by omega) (by omega) (by omega) (by omega) (by omega)

theorem nearest_call (M : ℕ) (x : ℝ) (s : MachineState)
    (hpc : s.pc=23) (hM : s.indices 37000=M) (hx : s.registers 20=x) :
    ∃ ticks final q,execute nodeProgram ticks s=some final ∧ final.pc=59 ∧
      ticks≤11*Nat.clog 2 (M+1)+22 ∧ final.indices 1=q ∧ q≤M ∧
      (∀ j : ℕ, j≤M → |x-(q:ℝ)|≤|x-(j:ℝ)|) ∧
      final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → final.indices i=s.indices i) ∧
      (∀ r : ℕ, 23 ≤ r → final.registers r=s.registers r) := by
  obtain ⟨ticks,f,q,he,hs,hpf,ht,hq,hqM,hnear,hxout,hm,hi,hr⟩:=
    nearestProgram_in_caller beforeNearest tailCode nearestReturn M x s
      (by simpa only [beforeNearest_length] using hpc) hM hx
  rw [←as_nearest_embed] at he hs
  refine ⟨ticks+1,{f with pc:=59},q,?_,rfl,by omega,hq,hqM,hnear,hm,hi,hr⟩
  rw [execute_add,he,Option.bind_some]
  exact nearest_return_jump f hs

end NLAPhaseNodeCalls
