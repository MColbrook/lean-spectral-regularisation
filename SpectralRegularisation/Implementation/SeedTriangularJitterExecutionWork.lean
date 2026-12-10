module

public import SpectralRegularisation.Implementation.SeedTriangularJitterStateWork

@[expose] public section

/-! Actual complete in-place real-diagonal shift with an exact charged clock.
No ordering, triangulation, initialized output, supplied trace or step bound
is needed for execution. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitter
open DeterministicSpectralRegularisation NLASeedTriangularJitterProgram
  NLASeedTriangularJitterMemory NLASeedTriangularJitterState

theorem shift_loop (initial : MachineState) :
    ∀ remaining j (current : MachineState),j+remaining=initial.indices 100000 →
      Invariant initial current j →
      ∃ final,execute diagonalShiftProgram (7*remaining+1) current=some final ∧
        Halted diagonalShiftProgram final ∧ final.pc=15 ∧
        Invariant initial {final with pc:=8} (initial.indices 100000) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j current hsum h
    have hj : j=initial.indices 100000 := by omega
    have hg : ¬current.indices 100100<current.indices 100000 := by rw [h.counter,h.count];omega
    refine ⟨{current with pc:=15},finish_execute current h.pc hg,shift_halted _ rfl,rfl,?_⟩
    simpa only [hj] using h.pc_reset
  | succ remaining ih =>
    intro j current hsum h
    have hg : current.indices 100100<current.indices 100000 := by rw [h.counter,h.count];omega
    have he:=body_execute current h.pc hg
    obtain ⟨final,hr,hh,hpc,hfinal⟩:=ih (j+1) (bodyResult current) (by omega) (next_invariant h)
    refine ⟨final,?_,hh,hpc,hfinal⟩
    rw [show 7*(remaining+1)+1=7+(7*remaining+1) by omega]
    exact NLAScalarTrialSelector.execute_trans diagonalShiftProgram _ _ current (bodyResult current) final he hr

structure Result (initial final : MachineState) : Prop where
  memory : final.memory=shiftedMemory (initial.indices 100000) (initial.indices 100001)
    (initial.registers 190) (initial.indices 100000) initial.memory
  step : final.registers 190=initial.registers 190
  indices : ∀ i,i < 100100 ∨ 100193 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,193 ≤ i → final.registers i=initial.registers i

theorem diagonalShiftProgram_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃ final,execute diagonalShiftProgram (7*initial.indices 100000+9) initial=some final ∧
      Halted diagonalShiftProgram final ∧ final.pc=15 ∧ Result initial final := by
  obtain ⟨final,heLoop,hh,hpc,h⟩:=shift_loop initial (initial.indices 100000) 0 (ready initial)
    (by omega) (initial_invariant initial)
  have he : execute diagonalShiftProgram (7*initial.indices 100000+9) initial=some final := by
    rw [show 7*initial.indices 100000+9=8+(7*initial.indices 100000+1) by omega]
    exact NLAScalarTrialSelector.execute_trans diagonalShiftProgram _ _ initial (ready initial) final
      (setup_execute initial hp) heLoop
  have hf:=execution_frames _ initial final he
  exact ⟨final,he,hh,hpc,⟨h.memory,h.step,hf.1,hf.2⟩⟩

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} :=
  ⟨h.memory,h.step,h.indices,h.reals⟩

theorem diagonalShiftProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length) :
    ∃ final,execute (embedProgram before diagonalShiftProgram after stop)
      (7*initial.indices 100000+9) initial=some final ∧
      (embedProgram before diagonalShiftProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+15 ∧ Result initial final := by
  obtain ⟨result,he,hh,hpc,hfinal⟩:=diagonalShiftProgram_correct {initial with pc:=0} rfl
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before diagonalShiftProgram after stop
    (7*initial.indices 100000+9) {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨relocateState before.length result,hembed,embedProgram_halt_target before _ after stop result hh,
    congrArg (before.length+·) hpc,⟨hfinal.memory,hfinal.step,hfinal.indices,hfinal.reals⟩⟩

theorem Result.memory_frame {initial final : MachineState} (h : Result initial final) (x : ℕ)
    (hx : x < initial.indices 100001 ∨
      initial.indices 100001+2*(initial.indices 100000*initial.indices 100000) ≤ x) :
    final.memory x=initial.memory x := by
  rw [h.memory]
  exact shiftedMemory_frame _ _ _ _ _ le_rfl x hx

end NLASeedTriangularJitter
end
