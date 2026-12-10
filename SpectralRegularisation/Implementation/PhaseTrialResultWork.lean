module

public import SpectralRegularisation.Implementation.PhaseFlagCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTrialResult
open DeterministicSpectralRegularisation

def trialProgram : Program := [
  .indexToReal 0 1 1,.div 0 0 31 2,.literal 1 1 3,.add 0 1 0 4,
  .mul 4 41 0 5,.mul 5 42 0 6,.halt]

def trialValue (z : ℂ) (D : ℝ) (j : ℕ) : ℂ := z*((1+(j:ℝ)/D:ℝ):ℂ)

def trialState (s : MachineState) : MachineState :=
  let scale := 1+(s.indices 1:ℝ)/s.registers 31
  let re := Function.update s.registers 0 scale
  let re := Function.update re 1 1
  let re := Function.update re 4 (s.registers 41*scale)
  {s with pc:=6,registers:=Function.update re 5 (s.registers 42*scale)}

theorem trialProgram_length : trialProgram.length=7 := by decide

theorem trial_execute (s : MachineState) (hp : s.pc=0) (hDenom : s.registers 31≠0) :
    execute trialProgram 6 s=some (trialState s) := by
  simp [execute,step,trialProgram,hp,trialState,hDenom]
  funext r
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem trialProgram_correct (z : ℂ) (D : ℝ) (hDenom : D≠0) (j : ℕ) (s : MachineState)
    (hp : s.pc=0) (hj : s.indices 1=j) (hD : s.registers 31=D)
    (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) :
    ∃ f,execute trialProgram 6 s=some f ∧ Halted trialProgram f ∧ f.pc=6 ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=trialValue z D j ∧
      f.memory=s.memory ∧ f.indices=s.indices ∧
      (∀ r : ℕ, 6≤r → f.registers r=s.registers r) := by
  refine ⟨trialState s,trial_execute s hp (by simpa [hD] using hDenom),?_,rfl,?_,rfl,rfl,?_⟩
  · simp [Halted,trialProgram,trialState]
  · apply Complex.ext <;> simp [trialState,trialValue,hj,hD,hzR,hzI,Complex.mul_re,Complex.mul_im]
  · intro r hr
    simp [trialState,Function.update_of_ne (by omega : r≠0),
      Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5)]

theorem trialProgram_in_caller (before after : Program) (stop : Instruction)
    (z : ℂ) (D : ℝ) (hDenom : D≠0) (j : ℕ) (s : MachineState)
    (hp : s.pc=before.length) (hj : s.indices 1=j) (hD : s.registers 31=D)
    (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) :
    ∃ f,execute (embedProgram before trialProgram after stop) 6 s=some f ∧
      (embedProgram before trialProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+6 ∧ (⟨f.registers 4,f.registers 5⟩:ℂ)=trialValue z D j ∧
      f.memory=s.memory ∧ f.indices=s.indices ∧
      (∀ r : ℕ, 6≤r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨f,he,hh,hpf,hz,hm,hi,hr⟩:=trialProgram_correct z D hDenom j initial rfl hj hD hzR hzI
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨relocateState before.length f,?_,?_,?_,hz,hm,hi,hr⟩
  · simpa only [hstart] using embedProgram_execute before trialProgram after stop 6 initial f he
  · exact embedProgram_halt_target before trialProgram after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseTrialResult
