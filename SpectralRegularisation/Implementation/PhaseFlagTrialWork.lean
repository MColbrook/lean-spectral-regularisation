module

public import SpectralRegularisation.Implementation.PhaseTrialResultWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagTrial
open DeterministicSpectralRegularisation NLAPhaseTrialResult NLAPhaseFlagExecution
open NLAScalarNodeAvoidance

def flagReturn : Instruction := .copy 0 0 123
def flagPrefix : Program := NLAPhaseFlagProgram.phaseProgram.map (relocateInstruction 0 flagReturn)
def selectProgram : Program := embedProgram flagPrefix trialProgram [] .halt
def selectClock (M count : ℕ) : ℕ := NLAPhaseFlagExecution.phaseClock M count+7

theorem flagPrefix_length : flagPrefix.length=123 := by
  simp [flagPrefix,NLAPhaseFlagProgram.phaseProgram_length]

theorem selectProgram_length : selectProgram.length=130 := by
  simp [selectProgram,embedProgram,flagPrefix_length,trialProgram_length]

theorem as_flag_embed : selectProgram=embedProgram [] NLAPhaseFlagProgram.phaseProgram
    (trialProgram.map (relocateInstruction 123 .halt)) flagReturn := by
  simp [selectProgram,embedProgram,flagPrefix,NLAPhaseFlagProgram.phaseProgram_length]

theorem selectProgram_words_correct (M count source base : ℕ) (D : ℝ) (z : ℂ)
    (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : count≤M)
    (hBefore : source+4*count≤base)
    (s : MachineState) (hp : s.pc=0) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hWord : s.registers 31=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) :
    ∃ ticks f j,execute selectProgram ticks s=some f ∧ Halted selectProgram f ∧
      f.pc=129 ∧ ticks≤selectClock M count ∧ f.indices 1=j ∧ j≤M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i : ℕ, i < count → trialThreshold D (leftWord s.memory source i)≤
        ‖NLAScalarNodeAvoidance.trialValue D j (leftWord s.memory source i) (rightWord s.memory source i)‖) ∧
      (∀ x : ℕ, x<base ∨ base+(M+1)≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 37100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t,u,j,he,hh,hpu,ht,hj,hjM,hpasses,hframe,hidx,hreal⟩:=
    NLAPhaseFlagCaller.phaseProgram_words_in_caller []
      (trialProgram.map (relocateInstruction 123 .halt)) flagReturn
      M count source base D hD hSpacing hCount hBefore s
      (by simpa using hp) hM hc hs hb hWord
  rw [←as_flag_embed] at he hh
  let v : MachineState:={u with pc:=123,registers:=Function.update u.registers 0 (u.registers 0)}
  have hstep : execute selectProgram 1 u=some v := by
    simp [execute,step,hh,flagReturn,v]
  have hvD : v.registers 31=D := by simpa [v] using (hreal 31 (by omega)).trans hWord
  have hvR : v.registers 41=z.re := by simpa [v] using (hreal 41 (by omega)).trans hzR
  have hvI : v.registers 42=z.im := by simpa [v] using (hreal 42 (by omega)).trans hzI
  obtain ⟨f,hend,hstop,hpf,hz,hm,hi,hr⟩:=trialProgram_in_caller flagPrefix [] .halt z D (by linarith) j v
    (by simp [v,flagPrefix_length]) hj hvD hvR hvI
  change execute selectProgram 6 v=some f at hend
  refine ⟨t+1+6,f,j,?_,hstop,?_,?_,?_,hjM,hz,hpasses,?_,?_,?_⟩
  · rw [execute_add,execute_add,he,Option.bind_some,hstep,Option.bind_some];exact hend
  · simpa only [flagPrefix_length] using hpf
  · unfold selectClock;omega
  · rw [hi];exact hj
  · intro x hx;rw [hm];exact hframe x hx
  · intro i h;rw [hi];exact hidx i h
  · intro r h;rw [hr r (by omega)];simpa [v] using hreal r h

theorem selectProgram_words_in_caller (before after : Program) (stop : Instruction)
    (M count source base : ℕ) (D : ℝ) (z : ℂ)
    (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : count≤M)
    (hBefore : source+4*count≤base)
    (s : MachineState) (hp : s.pc=before.length) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hWord : s.registers 31=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im) :
    ∃ ticks f j,execute (embedProgram before selectProgram after stop) ticks s=some f ∧
      (embedProgram before selectProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+129 ∧ ticks≤selectClock M count ∧ f.indices 1=j ∧ j≤M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i : ℕ, i < count → trialThreshold D (leftWord s.memory source i)≤
        ‖NLAScalarNodeAvoidance.trialValue D j (leftWord s.memory source i) (rightWord s.memory source i)‖) ∧
      (∀ x : ℕ, x<base ∨ base+(M+1)≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ, 37100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,j,he,hh,hpf,ht,hj,hjM,hz,hpasses,hframe,hi,hr⟩:=
    selectProgram_words_correct M count source base D z hD hSpacing hCount hBefore initial rfl hM hc hs hb hWord hzR hzI
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,j,?_,?_,?_,ht,hj,hjM,hz,hpasses,hframe,hi,hr⟩
  · simpa only [hstart] using embedProgram_execute before selectProgram after stop t initial f he
  · exact embedProgram_halt_target before selectProgram after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseFlagTrial
