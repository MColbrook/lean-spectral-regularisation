module

public import SpectralRegularisation.Implementation.PhaseFlagRowExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagRowCaller
open DeterministicSpectralRegularisation NLAPhaseFlagWrite NLAPhaseFlagRowProgram
open NLAPhaseFlagRowExecution NLAScalarNodeAvoidance

theorem rowProgram_in_caller (before after : Program) (stop : Instruction)
    (M base source row : ℕ) (D : ℝ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D) (a b : ℂ)
    (s : MachineState) (hp : s.pc=before.length) (hM : s.indices 37000=M)
    (hb : s.indices 37021=base) (hs : s.indices 37020=source) (hj : s.indices 37022=row)
    (hWord : s.registers 31=D)
    (haR : s.memory (source+4*row)=a.re) (haI : s.memory (source+4*row+1)=a.im)
    (hbR : s.memory (source+4*row+2)=b.re) (hbI : s.memory (source+4*row+3)=b.im) :
    ∃ ticks f q,execute (embedProgram before rowProgram after stop) ticks s=some f ∧
      (embedProgram before rowProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+97 ∧ ticks≤11*Nat.clog 2 (M+1)+80 ∧ f.indices 1=q ∧ q≤M ∧
      f.indices 37001≤1 ∧
      (∀ j : ℕ, j≤M → (j≠q ∨ f.indices 37001=0) → trialThreshold D a≤‖trialValue D j a b‖) ∧
      f.memory=markedMemory s.memory base q (f.indices 37001) ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 5 ≤ i → i≠37001 → i≠37024 → i≠37025 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,q,he,hh,hpf,ht,hq,hqM,hflag,hpasses,hmem,houtside,hidx,hreal⟩:=
    rowProgram_correct M base source row D hD hSpacing a b initial rfl hM hb hs hj hWord haR haI hbR hbI
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hflag,hpasses,hmem,houtside,hidx,hreal⟩
  · simpa only [hstart] using embedProgram_execute before rowProgram after stop t initial f he
  · exact embedProgram_halt_target before rowProgram after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseFlagRowCaller
