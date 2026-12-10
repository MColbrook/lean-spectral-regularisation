module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootRadiusNumericsWork

@[expose] public section

noncomputable section

namespace NLARadiusEnlargementMachine

open DeterministicSpectralRegularisation NLARootRadiusNumerics

/-- Input141 is m; the final source factor is computed from that natural
    input by actual conversion, multiplication and guarded division. -/
def enlargementProgram : Program := [
  .indexToReal 220 141 1,
  .mul 220 220 220 2,
  .literal 221 (2^35) 3,
  .mul 220 220 221 4,
  .literal 222 1 5,
  .div 223 222 220 6,
  .add 224 222 223 7,
  .div 13 13 224 8,
  .mul 14 14 224 9,
  .halt]

theorem enlargementProgram_length : enlargementProgram.length = 10 := by decide

def enlargedState (m : ℕ) (s : MachineState) : MachineState :=
  let regs := Function.update s.registers 220 ((m : ℝ)*(m : ℝ)*(2 : ℝ)^35)
  let regs := Function.update regs 221 ((2 : ℝ)^35)
  let regs := Function.update regs 222 1
  let regs := Function.update regs 223 (relativeRadiusError m)
  let regs := Function.update regs 224 (1+relativeRadiusError m)
  let regs := Function.update regs 13 (s.registers 13/(1+relativeRadiusError m))
  {s with pc := 9,registers := Function.update regs 14 (s.registers 14*(1+relativeRadiusError m))}

theorem enlargementProgram_execute (m : ℕ) (hm : 2 ≤ m) (s : MachineState)
    (hpc : s.pc = 0) (hM : s.indices 141 = m) :
    execute enlargementProgram 9 s = some (enlargedState m s) := by
  have hβ : 1+relativeRadiusError m ≠ 0 := by
    have hρ := relative_error_positive_small hm
    linarith [hρ.1]
  have hm0 : m ≠ 0 := by omega
  have hρnorm : relativeRadiusError m =
      (1/34359738368 : ℝ)*((m : ℝ)⁻¹*(m : ℝ)⁻¹) := by
    norm_num [relativeRadiusError,pow_two] <;> ring
  have hβnorm : 1+(1/34359738368 : ℝ)*((m : ℝ)⁻¹*(m : ℝ)⁻¹) ≠ 0 := by
    rw [← hρnorm]
    exact hβ
  norm_num [execute,step,enlargementProgram,hpc,hM,hm0,hρnorm,hβnorm,enlargedState]
  funext i
  by_cases hi : i = 220 <;> simp [Function.update_apply,hi]

theorem enlargementProgram_correct (m : ℕ) (hm : 2 ≤ m) (s : MachineState)
    (hpc : s.pc = 0) (hM : s.indices 141 = m) :
    ∃ final, execute enlargementProgram 9 s = some final ∧ Halted enlargementProgram final ∧
      final.pc = 9 ∧ final.registers 13 = s.registers 13/(1+relativeRadiusError m) ∧
      final.registers 14 = s.registers 14*(1+relativeRadiusError m) ∧
      final.registers 223 = relativeRadiusError m ∧ final.registers 224 = 1+relativeRadiusError m ∧
      final.memory = s.memory ∧ final.indices = s.indices ∧
      (∀ i, i ∉ [13,14,220,221,222,223,224] → final.registers i = s.registers i) := by
  refine ⟨enlargedState m s,enlargementProgram_execute m hm s hpc hM,?_,rfl,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp [Halted,enlargedState,enlargementProgram]
  · simp [enlargedState]
  · simp [enlargedState]
  · simp [enlargedState]
  · simp [enlargedState]
  · intro i hi
    simp at hi
    simp [enlargedState,Function.update_of_ne hi.1,Function.update_of_ne hi.2.1,
      Function.update_of_ne hi.2.2.1,Function.update_of_ne hi.2.2.2.1,
      Function.update_of_ne hi.2.2.2.2.1,Function.update_of_ne hi.2.2.2.2.2.1,
      Function.update_of_ne hi.2.2.2.2.2.2]

theorem enlargementProgram_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (hm : 2 ≤ m) (s : MachineState) (hpc : s.pc = before.length) (hM : s.indices 141 = m) :
    ∃ final, execute (embedProgram before enlargementProgram after stop) 9 s = some final ∧
      (embedProgram before enlargementProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+9 ∧ final.registers 13 = s.registers 13/(1+relativeRadiusError m) ∧
      final.registers 14 = s.registers 14*(1+relativeRadiusError m) ∧
      final.registers 223 = relativeRadiusError m ∧ final.registers 224 = 1+relativeRadiusError m ∧
      final.memory = s.memory ∧ final.indices = s.indices ∧
      (∀ i, i ∉ [13,14,220,221,222,223,224] → final.registers i = s.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hL,hU,hρ,hβ,hMem,hIx,hReg⟩ :=
    enlargementProgram_correct m hm {s with pc := 0} rfl hM
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before enlargementProgram after stop 9 {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before enlargementProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hL,hU,hρ,hβ,hMem,hIx,hReg⟩

end NLARadiusEnlargementMachine

end
