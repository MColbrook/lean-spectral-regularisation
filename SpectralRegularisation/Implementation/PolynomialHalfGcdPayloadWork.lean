module

public import SpectralRegularisation.Implementation.PolynomialMatrixJoinWork
public import SpectralRegularisation.Implementation.ResultantScalarFactorMachineWork

@[expose] public section

/-! Actual return-payload publication and determinant-parity composition.
The matrix pointer/count already name the computed ordinary transform. No
child result or recursive trace is manufactured by this scalar wrapper. -/

noncomputable section
namespace NLAPolynomialHalfGcdPayload
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAResultantScalarFactorMachine (word)

def publishProgram : Program := [
  .indexLiteral 1550 0 1,.indexAdd 1620 1511 1550 2,.indexAdd 1621 1516 1550 3,
  .copy 48 32 4,.copy 49 33 5,.copy 50 36 6,.copy 51 37 7,
  .indexBranchLT 1550 1516 8 9,.literal 52 (-1) 10,.literal 52 1 10,
  .literal 53 0 11,.halt]

def published (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1550 0
  let ix := Function.update ix 1620 (s.indices 1511)
  let ix := Function.update ix 1621 (s.indices 1516)
  let re := Function.update s.registers 48 (s.registers 32)
  let re := Function.update re 49 (s.registers 33)
  let re := Function.update re 50 (s.registers 36)
  let re := Function.update re 51 (s.registers 37)
  let re := Function.update re 52 (if s.indices 1516 = 0 then 1 else -1)
  {s with pc := 11,indices := ix,registers := Function.update re 53 0}

theorem publishProgram_length : publishProgram.length = 12 := rfl

theorem publishProgram_execute (s : MachineState) (hpc : s.pc = 0) :
    execute publishProgram 10 s = some (published s) := by
  by_cases h : s.indices 1516 = 0
  · simp [execute,step,publishProgram,published,hpc,h]
  · have hp : 0 < s.indices 1516 := Nat.pos_of_ne_zero h
    simp [execute,step,publishProgram,published,hpc,h,hp]

theorem published_values (s : MachineState) (hp : s.indices 1516 ≤ 1) :
    (published s).indices 1620 = s.indices 1511 ∧
    (published s).indices 1621 = s.indices 1516 ∧
    word (published s) 48 49 = word s 32 33 ∧
    word (published s) 50 51 = word s 36 37 ∧
    word (published s) 52 53 = (-1:ℂ)^(s.indices 1516) := by
  have h : s.indices 1516 = 0 ∨ s.indices 1516 = 1 := by omega
  rcases h with h|h <;> simp [published,word,h,Complex.ext_iff]

theorem published_index_frame (s : MachineState) (i : ℕ)
    (h50 : i ≠ 1550) (h20 : i ≠ 1620) (h21 : i ≠ 1621) :
    (published s).indices i = s.indices i := by
  simp [published,Function.update_of_ne h50,Function.update_of_ne h20,Function.update_of_ne h21]

theorem published_register_frame (s : MachineState) (i : ℕ)
    (hi : i < 48 ∨ 54 ≤ i) : (published s).registers i = s.registers i := by
  have h48 : i ≠ 48 := by omega
  have h49 : i ≠ 49 := by omega
  have h50 : i ≠ 50 := by omega
  have h51 : i ≠ 51 := by omega
  have h52 : i ≠ 52 := by omega
  have h53 : i ≠ 53 := by omega
  simp [published,Function.update_of_ne h48,Function.update_of_ne h49,
    Function.update_of_ne h50,Function.update_of_ne h51,Function.update_of_ne h52,Function.update_of_ne h53]

theorem publishProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hp : s.indices 1516 ≤ 1) :
    ∃ final, execute publishProgram 10 s = some final ∧ Halted publishProgram final ∧ final.pc = 11 ∧
      final.indices 1620 = s.indices 1511 ∧ final.indices 1621 = s.indices 1516 ∧
      word final 48 49 = word s 32 33 ∧ word final 50 51 = word s 36 37 ∧
      word final 52 53 = (-1:ℂ)^(s.indices 1516) ∧ final.memory = s.memory ∧
      (∀ i, i ≠ 1550 → i ≠ 1620 → i ≠ 1621 → final.indices i = s.indices i) ∧
      (∀ i, i < 48 ∨ 54 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨degree,parity,weight,leading,determinant⟩ := published_values s hp
  exact ⟨published s,publishProgram_execute s hpc,rfl,rfl,degree,parity,weight,leading,determinant,
    rfl,published_index_frame s,published_register_frame s⟩

theorem publishProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) (hp : s.indices 1516 ≤ 1) :
    ∃ final, execute (embedProgram before publishProgram after stop) 10 s = some final ∧
      (embedProgram before publishProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+11 ∧
      final.indices 1620 = s.indices 1511 ∧ final.indices 1621 = s.indices 1516 ∧
      word final 48 49 = word s 32 33 ∧ word final 50 51 = word s 36 37 ∧
      word final 52 53 = (-1:ℂ)^(s.indices 1516) ∧ final.memory = s.memory ∧
      (∀ i, i ≠ 1550 → i ≠ 1620 → i ≠ 1621 → final.indices i = s.indices i) ∧
      (∀ i, i < 48 ∨ 54 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨final,he,hh,hpFinal,rest⟩ := publishProgram_correct {s with pc := 0} rfl hp
  have hs : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heAll := embedProgram_execute before publishProgram after stop 10 {s with pc := 0} final he
  rw [hs] at heAll
  exact ⟨relocateState before.length final,heAll,embedProgram_halt_target before publishProgram after stop final hh,
    congrArg (before.length+·) hpFinal,rest⟩

def parityProgram : Program := [
  .indexLiteral 1551 2 1,.indexAdd 1516 1516 1621 2,
  .indexBranchLT 1516 1551 4 3,.indexLiteral 1516 0 4,.halt]

def combined (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1551 2
  {s with pc := 4,indices := Function.update ix 1516 ((s.indices 1516+s.indices 1621)%2)}

theorem parityProgram_length : parityProgram.length = 5 := rfl

theorem parityProgram_execute (s : MachineState) (hpc : s.pc = 0)
    (hp : s.indices 1516 ≤ 1) (hq : s.indices 1621 ≤ 1) :
    ∃ ticks, execute parityProgram ticks s = some (combined s) ∧ ticks ≤ 4 := by
  have hsum : s.indices 1516+s.indices 1621 ≤ 2 := by omega
  by_cases h : s.indices 1516+s.indices 1621 < 2
  · refine ⟨3,?_,by omega⟩
    simp [execute,step,parityProgram,combined,hpc,h,Nat.mod_eq_of_lt h]
  · have he : s.indices 1516+s.indices 1621 = 2 := by omega
    refine ⟨4,?_,by omega⟩
    simp [execute,step,parityProgram,combined,hpc,he]

theorem combined_values (s : MachineState) :
    (combined s).indices 1516 = (s.indices 1516+s.indices 1621)%2 ∧
    (combined s).indices 1516 ≤ 1 := by
  simp [combined]
  omega

theorem combined_determinant (s : MachineState)
    (hp : s.indices 1516 ≤ 1) (hq : s.indices 1621 ≤ 1) :
    (-1:ℂ)^((combined s).indices 1516) = (-1:ℂ)^(s.indices 1621)*(-1:ℂ)^(s.indices 1516) := by
  have h : s.indices 1516 = 0 ∨ s.indices 1516 = 1 := by omega
  have h' : s.indices 1621 = 0 ∨ s.indices 1621 = 1 := by omega
  rcases h with h|h <;> rcases h' with h'|h' <;> simp [combined,h,h']

theorem combined_index_frame (s : MachineState) (i : ℕ) (h16 : i ≠ 1516) (h51 : i ≠ 1551) :
    (combined s).indices i = s.indices i := by
  simp [combined,Function.update_of_ne h16,Function.update_of_ne h51]

theorem parityProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hp : s.indices 1516 ≤ 1) (hq : s.indices 1621 ≤ 1) :
    ∃ ticks final, execute parityProgram ticks s = some final ∧ Halted parityProgram final ∧ final.pc = 4 ∧
      final.indices 1516 = (s.indices 1516+s.indices 1621)%2 ∧ final.indices 1516 ≤ 1 ∧
      (-1:ℂ)^(final.indices 1516) = (-1:ℂ)^(s.indices 1621)*(-1:ℂ)^(s.indices 1516) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 1516 → i ≠ 1551 → final.indices i = s.indices i) ∧ ticks ≤ 4 := by
  obtain ⟨ticks,he,ht⟩ := parityProgram_execute s hpc hp hq
  obtain ⟨value,bound⟩ := combined_values s
  exact ⟨ticks,combined s,he,rfl,rfl,value,bound,combined_determinant s hp hq,rfl,rfl,combined_index_frame s,ht⟩

end NLAPolynomialHalfGcdPayload
end
