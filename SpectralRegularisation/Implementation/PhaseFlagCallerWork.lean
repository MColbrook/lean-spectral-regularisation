module

public import SpectralRegularisation.Implementation.PhaseFlagExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagCaller
open DeterministicSpectralRegularisation NLAPhaseFlagProgram NLAPhaseFlagExecution
open NLAScalarNodeAvoidance

theorem phaseProgram_words_in_caller (before after : Program) (stop : Instruction)
    (M count source base : ℕ) (D : ℝ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (hCount : count≤M) (hBefore : source+4*count≤base)
    (s : MachineState) (hp : s.pc=before.length) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hWord : s.registers 31=D) :
    ∃ ticks f q,execute (embedProgram before phaseProgram after stop) ticks s=some f ∧
      (embedProgram before phaseProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+122 ∧ ticks≤phaseClock M count ∧ f.indices 1=q ∧ q≤M ∧
      (∀ i : ℕ, i<count → trialThreshold D (leftWord s.memory source i)≤
        ‖trialValue D q (leftWord s.memory source i) (rightWord s.memory source i)‖) ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 37100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,q,he,hh,hpf,ht,hq,hqM,hpasses,hframe,hidx,hreal⟩:=
    phaseProgram_words_correct M count source base D hD hSpacing hCount hBefore initial rfl hM hc hs hb hWord
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hpasses,hframe,hidx,hreal⟩
  · simpa only [hstart] using embedProgram_execute before phaseProgram after stop t initial f he
  · exact embedProgram_halt_target before phaseProgram after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseFlagCaller
