module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.HullWordStackWork

@[expose] public section

noncomputable section

namespace NLAHullStackPushMachine

open DeterministicSpectralRegularisation NLAHullWordStack

/-- Input170 is stack length,171 is its base,172 is the new natural index,
    and227 is its norm-square word. Both physical words are actually written. -/
def pushProgram : Program := [
  .indexLiteral 177 1 1,
  .indexLiteral 178 2 2,
  .indexMul 182 170 178 3,
  .indexAdd 181 171 182 4,
  .indexToReal 0 172 5,
  .write 181 0 6,
  .indexAdd 181 181 177 7,
  .write 181 227 8,
  .indexAdd 170 170 177 9,
  .halt]

theorem pushProgram_length : pushProgram.length = 10 := by decide

def pushState (s : MachineState) : MachineState :=
  let L := s.indices 170
  let base := s.indices 171
  let index := s.indices 172
  let ix := Function.update s.indices 177 1
  let ix := Function.update ix 178 2
  let ix := Function.update ix 182 (2*L)
  let ix := Function.update ix 181 (base+2*L+1)
  let ix := Function.update ix 170 (L+1)
  let mem := Function.update s.memory (base+2*L) (index : ℝ)
  {s with
    pc := 9
    indices := ix
    registers := Function.update s.registers 0 (index : ℝ)
    memory := Function.update mem (base+2*L+1) (s.registers 227)}

theorem pushProgram_execute (s : MachineState) (hpc : s.pc = 0) :
    execute pushProgram 9 s = some (pushState s) := by
  simp [execute,step,pushProgram,hpc,pushState,Nat.mul_comm 2]

theorem pushProgram_correct (stack : List WordVertex) (v : WordVertex) (base : ℕ)
    (s : MachineState) (hpc : s.pc = 0) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) :
    ∃ final, execute pushProgram 9 s = some final ∧ Halted pushProgram final ∧ final.pc = 9 ∧
      final.indices 170 = (v :: stack).length ∧ final.indices 177 = 1 ∧ final.indices 178 = 2 ∧
      StackRep final.memory base (v :: stack) ∧
      (∀ a, a < base+2*stack.length ∨ base+2*stack.length+2 ≤ a → final.memory a = s.memory a) ∧
      (∀ a, a ≠ 170 → a ≠ 177 → a ≠ 178 → a ≠ 181 → a ≠ 182 → final.indices a = s.indices a) ∧
      (∀ a, 1 ≤ a → final.registers a = s.registers a) := by
  have hMemory : (pushState s).memory = pushedMemory s.memory base stack v := by
    simp [pushState,pushedMemory,hCount,hBase,hIndex,hWord]
  refine ⟨pushState s,pushProgram_execute s hpc,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Halted,pushState,pushProgram]
  · simp [pushState,hCount]
  · simp [pushState]
  · simp [pushState]
  · rw [hMemory]
    exact stackRep_push s.memory base stack v hRep
  · intro a ha
    rw [congrFun hMemory a]
    exact pushedMemory_frame s.memory base stack v a ha
  · intro a ha170 ha177 ha178 ha181 ha182
    simp [pushState,Function.update_of_ne ha170,Function.update_of_ne ha177,Function.update_of_ne ha178,
      Function.update_of_ne ha181,Function.update_of_ne ha182]
  · intro a ha
    simp [pushState,Function.update_of_ne (by omega : a ≠ 0)]

theorem pushProgram_in_caller (before after : Program) (stop : Instruction)
    (stack : List WordVertex) (v : WordVertex) (base : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) :
    ∃ final, execute (embedProgram before pushProgram after stop) 9 s = some final ∧
      (embedProgram before pushProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+9 ∧
      final.indices 170 = (v :: stack).length ∧ final.indices 177 = 1 ∧ final.indices 178 = 2 ∧
      StackRep final.memory base (v :: stack) ∧
      (∀ a, a < base+2*stack.length ∨ base+2*stack.length+2 ≤ a → final.memory a = s.memory a) ∧
      (∀ a, a ≠ 170 → a ≠ 177 → a ≠ 178 → a ≠ 181 → a ≠ 182 → final.indices a = s.indices a) ∧
      (∀ a, 1 ≤ a → final.registers a = s.registers a) := by
  obtain ⟨final,hRun,hHalt,hPc,hCountF,hOne,hTwo,hRepF,hMem,hIx,hReg⟩ :=
    pushProgram_correct stack v base {s with pc := 0} rfl hCount hBase hIndex hWord hRep
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before pushProgram after stop 9 {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before pushProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCountF,hOne,hTwo,hRepF,hMem,hIx,hReg⟩

end NLAHullStackPushMachine

end
