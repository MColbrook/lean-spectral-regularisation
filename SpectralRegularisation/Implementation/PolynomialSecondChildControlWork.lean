module

public import SpectralRegularisation.Implementation.PolynomialFirstChildControlWork
public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork

@[expose] public section

/-! Reuse the checked complete frame-save/child-clear entry, then execute a
single ordinary-memory patch of its saved parent stage from first to second
return. No saved-frame write or child execution is assumed as a trace. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialSecondChildControl

open DeterministicSpectralRegularisation
open NLAPolynomialFirstReturn (sequence sequence_execute)

def stageAddress (s : MachineState) : ℕ := s.indices 1605+(s.indices 1590-39)+6
def patchProgram : Program := [
  .indexLiteral 1660 39 1,.indexSub 1661 1590 1660 2,.indexAdd 1661 1605 1661 3,
  .indexLiteral 1660 6 4,.indexAdd 1661 1661 1660 5,.literal 0 2 6,.write 1661 0 7,.halt]
def patched (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 1660 6) 1661 (stageAddress s)
    registers := Function.update s.registers 0 2
    memory := Function.update s.memory (stageAddress s) 2}
def enterProgram : Program := sequence NLAPolynomialFirstChildControl.enterProgram patchProgram

theorem patchProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute patchProgram 7 s = some (patched s) ∧ Halted patchProgram (patched s) := by
  constructor
  · simp [execute,step,patchProgram,patched,stageAddress,hpc]
    funext i
    by_cases h60 : i = 1660 <;> by_cases h61 : i = 1661 <;> simp [h60,h61]
  · rfl

theorem patched_stage (s : MachineState) : (patched s).memory (stageAddress s) = 2 := by
  simp [patched]

theorem patched_memory (s : MachineState) (x : ℕ) (hx : x ≠ stageAddress s) :
    (patched s).memory x = s.memory x := by
  exact Function.update_of_ne hx _ _

theorem patched_index (s : MachineState) (i : ℕ) (h60 : i ≠ 1660) (h61 : i ≠ 1661) :
    (patched s).indices i = s.indices i := by
  simp [patched,Function.update_of_ne h60,Function.update_of_ne h61]

theorem patched_real (s : MachineState) (i : ℕ) (hi : i ≠ 0) :
    (patched s).registers i = s.registers i := by
  exact Function.update_of_ne hi _ _

theorem patchProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length) :
    ∃ final, execute (embedProgram before patchProgram after stop) 7 s = some final ∧
      (embedProgram before patchProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+7 ∧
      final.memory = Function.update s.memory (stageAddress s) 2 ∧
      (∀ i, i ≠ 1660 → i ≠ 1661 → final.indices i = s.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = s.registers i) := by
  obtain ⟨hRun,hHalt⟩ := patchProgram_correct {s with pc := 0} rfl
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before patchProgram after stop 7 {s with pc := 0} _ hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length (patched {s with pc := 0}),hAll,
    embedProgram_halt_target before patchProgram after stop _ hHalt,rfl,rfl,
    patched_index _,patched_real _⟩

theorem enterProgram_length : enterProgram.length = 216 := by
  simp [enterProgram,NLAPolynomialFirstReturn.sequence_length,
    NLAPolynomialFirstChildControl.enterProgram_length,patchProgram]

theorem enterProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute enterProgram 215 initial = some final ∧ Halted enterProgram final ∧ final.pc = 215 ∧
      final.indices 1500 = initial.indices 1305 ∧ final.indices 1501 = initial.indices 1284 ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+initial.indices 1305*2 ∧
      final.indices 1504 = initial.indices 1504+(initial.indices 1305+initial.indices 1284)*2 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) =
        if i = 6 then 2 else ((NLAPolynomialFirstChildControl.cached initial).indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+39 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        i ≠ 1660 → i ≠ 1661 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨v,ev,sv,pcV,nV,mV,fV,gV,wV,clearV,cursorV,naturalsV,scalarsV,memV,ixV,regV⟩ :=
    NLAPolynomialFirstChildControl.enterProgram_correct initial hpc
  obtain ⟨ep,sp⟩ := patchProgram_correct {v with pc := 0} rfl
  have address : stageAddress {v with pc := 0} = initial.indices 1605+initial.indices 1590+6 := by
    dsimp [stageAddress]
    rw [ixV 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),cursorV]
    omega
  have whole := sequence_execute NLAPolynomialFirstChildControl.enterProgram patchProgram 207 7
    initial v (patched {v with pc := 0}) ev sv ep sp
  refine ⟨_,whole.1,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [relocateState,patched,NLAPolynomialFirstChildControl.enterProgram_length]
  · exact (patched_index _ 1500 (by decide) (by decide)).trans nV
  · exact (patched_index _ 1501 (by decide) (by decide)).trans mV
  · exact (patched_index _ 1502 (by decide) (by decide)).trans fV
  · exact (patched_index _ 1503 (by decide) (by decide)).trans gV
  · exact (patched_index _ 1504 (by decide) (by decide)).trans wV
  · intro i hi hj
    exact (patched_index _ (1500+i) (by omega) (by omega)).trans (clearV i hi hj)
  · exact (patched_index _ 1590 (by decide) (by decide)).trans cursorV
  · intro i hi
    change (patched {v with pc := 0}).memory _ = _
    by_cases h6 : i = 6
    · subst i
      simpa only [address,ite_true] using patched_stage {v with pc := 0}
    · rw [ite_eq_right h6]
      exact (patched_memory {v with pc := 0} _ (by rw [address];omega)).trans (naturalsV i hi)
  · intro i hi
    exact (patched_memory {v with pc := 0} _ (by rw [address];omega)).trans (scalarsV i hi)
  · intro x hx
    exact (patched_memory {v with pc := 0} x (by rw [address];rcases hx with h|h <;> omega)).trans (memV x hx)
  · intro i hi h6 h10 h11 h12 h13 h14 h16 h60 h61
    exact (patched_index _ i h60 h61).trans (ixV i hi h6 h10 h11 h12 h13 h14 h16)
  · intro i hi
    exact (patched_real _ i (by omega)).trans (regV i hi)

theorem enterProgram_in_caller (before after : Program) (stop : Instruction) (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before enterProgram after stop) 215 initial = some final ∧
      (embedProgram before enterProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+215 ∧
      final.indices 1500 = initial.indices 1305 ∧ final.indices 1501 = initial.indices 1284 ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+initial.indices 1305*2 ∧
      final.indices 1504 = initial.indices 1504+(initial.indices 1305+initial.indices 1284)*2 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) =
        if i = 6 then 2 else ((NLAPolynomialFirstChildControl.cached initial).indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+39 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        i ≠ 1660 → i ≠ 1661 → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hRest⟩ := enterProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before enterProgram after stop 215 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before enterProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialSecondChildControl
end
