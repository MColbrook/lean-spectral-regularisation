module

public import SpectralRegularisation.Implementation.PhaseFlagLoadWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagRowProgram
open DeterministicSpectralRegularisation NLAPhaseFlagLoad NLAPhaseFlagWrite
open NLAPhaseNodeProgram NLAPhaseNodeCaller
open NLAScalarNodeAvoidance

def loadReturn : Instruction := .copy 0 0 12
def nodeReturn : Instruction := .copy 0 0 92
def beforeNode : Program := loadProgram.map (relocateInstruction 0 loadReturn)
def mappedMark : Program := markProgram.map (relocateInstruction 92 .halt)
def rowProgram : Program := embedProgram beforeNode nodeProgram mappedMark nodeReturn
def beforeMark : Program := beforeNode++nodeProgram.map (relocateInstruction 12 nodeReturn)

theorem beforeNode_length : beforeNode.length=12 := by simp [beforeNode,loadProgram_length]
theorem beforeMark_length : beforeMark.length=92 := by simp [beforeMark,beforeNode_length,nodeProgram_length]
theorem rowProgram_length : rowProgram.length=98 := by simp [rowProgram,embedProgram,beforeNode_length,mappedMark,nodeProgram_length,markProgram_length]

theorem as_load_embed : rowProgram=embedProgram [] loadProgram
    (nodeProgram.map (relocateInstruction 12 nodeReturn)++mappedMark) loadReturn := by
  simp [rowProgram,embedProgram,beforeNode,loadProgram_length,List.append_assoc]

theorem as_mark_embed : rowProgram=embedProgram beforeMark markProgram [] .halt := by
  simp [rowProgram,embedProgram,beforeMark,beforeNode_length,nodeProgram_length,mappedMark,List.append_assoc]

theorem copy_jump (s : MachineState) (next : ℕ)
    (h : rowProgram[s.pc]?=some (.copy 0 0 next)) :
    execute rowProgram 1 s=some {s with pc:=next} := by
  simp [execute,step,h]

theorem load_call (s : MachineState) (hp : s.pc=0) :
    execute rowProgram 12 s=some {loadState s with pc:=12} := by
  have h:=embedProgram_execute [] loadProgram
    (nodeProgram.map (relocateInstruction 12 nodeReturn)++mappedMark) loadReturn 11 s (loadState s) (load_execute s hp)
  have hzero : ∀ t : MachineState, relocateState 0 t=t := by intro t;cases t;simp [relocateState]
  simp only [List.length_nil,hzero] at h
  rw [←as_load_embed] at h
  have hh : Halted loadProgram (loadState s) := by simp [Halted,loadProgram,loadState]
  have hs:=embedProgram_halt_target [] loadProgram
    (nodeProgram.map (relocateInstruction 12 nodeReturn)++mappedMark) loadReturn (loadState s) hh
  simp only [List.length_nil,hzero] at hs
  rw [←as_load_embed] at hs
  change execute rowProgram (11+1) s=some _
  rw [execute_add,h,Option.bind_some]
  exact copy_jump (loadState s) 12 hs

theorem node_call (M : ℕ) (D : ℝ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (a b : ℂ) (s : MachineState) (hp : s.pc=12) (hM : s.indices 37000=M)
    (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im) (hWord : s.registers 31=D) :
    ∃ ticks f q,execute rowProgram ticks s=some f ∧ f.pc=92 ∧
      ticks≤11*Nat.clog 2 (M+1)+63 ∧ f.indices 1=q ∧ q≤M ∧ f.indices 37001≤1 ∧
      (∀ j : ℕ, j≤M → (j≠q ∨ f.indices 37001=0) → trialThreshold D a≤‖trialValue D j a b‖) ∧
      f.memory=s.memory ∧ (∀ i : ℕ, 5 ≤ i → i≠37001 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 27 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t,f,q,he,hs,hpf,ht,hq,hqM,hflag,hpasses,hmem,hidx,hreal⟩:=
    nodeProgram_in_caller beforeNode mappedMark nodeReturn M D hD hSpacing a b s
      (by simpa only [beforeNode_length] using hp) hM haR haI hbR hbI hWord
  change execute rowProgram t s=some f at he
  change rowProgram[f.pc]?=some nodeReturn at hs
  refine ⟨t+1,{f with pc:=92},q,?_,rfl,by omega,hq,hqM,hflag,hpasses,hmem,hidx,hreal⟩
  rw [execute_add,he,Option.bind_some]
  exact copy_jump f 92 hs

theorem mark_call (s : MachineState) (hp : s.pc=92) :
    ∃ ticks f,execute rowProgram ticks s=some f ∧ Halted rowProgram f ∧
      f.pc=97 ∧ ticks≤5 ∧
      f.memory=markedMemory s.memory (s.indices 37021) (s.indices 1) (s.indices 37001) ∧
      (∀ i : ℕ, i≠37024 → i≠37025 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 1 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,he,hh,hpf,ht,hmem,hidx,hreal⟩:=markProgram_correct initial rfl
  have hstart : relocateState beforeMark.length initial=s := by
    cases s;simp_all only [initial,relocateState,beforeMark_length,Nat.add_zero]
  have h:=embedProgram_execute beforeMark markProgram [] .halt t initial f he
  rw [hstart,←as_mark_embed] at h
  refine ⟨t,relocateState beforeMark.length f,h,?_,?_,ht,hmem,hidx,hreal⟩
  · change rowProgram[(relocateState beforeMark.length f).pc]?=some .halt
    rw [as_mark_embed]
    exact embedProgram_halt_target beforeMark markProgram [] .halt f hh
  · simp [relocateState,beforeMark_length,hpf]

end NLAPhaseFlagRowProgram
