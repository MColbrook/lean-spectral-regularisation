module

public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork

@[expose] public section

/-! Actual numerical half-degree cut for balanced polynomial recursion.
The degree itself is supplied by the independently checked ordinary-word scan.
No half-cut, quotient, remainder, one or zero word is an input. -/

noncomputable section
namespace NLAPolynomialHalfCutMachine

open DeterministicSpectralRegularisation

def prefixCode : Program := [
  .indexLiteral 2 0 1,.indexLiteral 1285 1 2,.indexAdd 64 1130 1285 3]

def halfCutProgram : Program :=
  embedProgram prefixCode (NLAFixedNaturalQuotient.quotientProgram 2) [.halt] (.indexAdd 1283 66 2 11)

def ready (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1285 1
  {s with pc := 3,indices := Function.update ix 64 (s.indices 1130+1)}

def finished (s : MachineState) : MachineState :=
  {s with pc := 11,indices := Function.update s.indices 1283 (s.indices 66)}

theorem prefixCode_length : prefixCode.length = 3 := rfl

theorem halfCutProgram_length : halfCutProgram.length = 12 := by
  simp [halfCutProgram,embedProgram,prefixCode_length,NLAFixedNaturalQuotient.quotientProgram_length]

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute halfCutProgram 3 s = some (ready s) := by
  simp [execute,step,halfCutProgram,embedProgram,prefixCode,ready,hpc]

theorem stop_execute (s : MachineState)
    (hStop : halfCutProgram[s.pc]? = some (.indexAdd 1283 66 2 11)) (hZero : s.indices 2 = 0) :
    execute halfCutProgram 1 s = some (finished s) := by
  simp [execute,step,hStop,hZero,finished]

theorem final_halted (s : MachineState) (hpc : s.pc = 11) : Halted halfCutProgram s := by
  have hLen : (prefixCode++(NLAFixedNaturalQuotient.quotientProgram 2).map
      (relocateInstruction prefixCode.length (.indexAdd 1283 66 2 11))).length = 11 := by
    simp [prefixCode_length,NLAFixedNaturalQuotient.quotientProgram_length]
  change (prefixCode++(NLAFixedNaturalQuotient.quotientProgram 2).map
      (relocateInstruction prefixCode.length (.indexAdd 1283 66 2 11))++[.halt])[s.pc]? = some .halt
  rw [hpc,List.getElem?_append_right (by rw [hLen]),hLen,Nat.sub_self]
  rfl

theorem halfCutProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ ticks final, execute halfCutProgram ticks initial = some final ∧ Halted halfCutProgram final ∧
      final.pc = 11 ∧ final.indices 1283 = (initial.indices 1130+1)/2 ∧
      final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, 70 ≤ i → i ≠ 1283 → i ≠ 1285 → final.indices i = initial.indices i) ∧
      ticks ≤ 3*initial.indices 1130+12 := by
  obtain ⟨ticks,v,hRun,hStop,hPc,hCut,hRem,hMem,hReg,hIx,hCost⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_in_caller prefixCode [.halt] (.indexAdd 1283 66 2 11)
      2 (by decide) (ready initial) (by simp [ready,prefixCode_length])
  change execute halfCutProgram ticks (ready initial) = some v at hRun
  change halfCutProgram[v.pc]? = some (.indexAdd 1283 66 2 11) at hStop
  have hZero : v.indices 2 = 0 := by
    simpa [ready] using hIx 2 (by decide) (by decide) (by decide) (by decide)
  have e0 := setup_execute initial hpc
  have e1 := stop_execute v hStop hZero
  have eAll := NLAScalarTrialSelector.execute_trans _ 3 ticks initial _ v e0 hRun
  have eAll := NLAScalarTrialSelector.execute_trans _ (3+ticks) 1 initial v _ eAll e1
  refine ⟨3+ticks+1,finished v,eAll,final_halted _ rfl,rfl,?_,hMem,hReg,?_,?_⟩
  · simpa [finished,ready] using hCut
  · intro i hi hi1283 hi1285
    simp only [finished,Function.update_of_ne hi1283]
    rw [hIx i (by omega) (by omega) (by omega) (by omega)]
    simp [ready,Function.update_of_ne hi1285,Function.update_of_ne (by omega : i ≠ 64),
      Function.update_of_ne (by omega : i ≠ 2)]
  · have hBound : ticks ≤ 3*(initial.indices 1130+1)+5 := by simpa [ready] using hCost
    omega

theorem halfCutProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ ticks final, execute (embedProgram before halfCutProgram after stop) ticks initial = some final ∧
      (embedProgram before halfCutProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+11 ∧ final.indices 1283 = (initial.indices 1130+1)/2 ∧
      final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, 70 ≤ i → i ≠ 1283 → i ≠ 1285 → final.indices i = initial.indices i) ∧
      ticks ≤ 3*initial.indices 1130+12 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCut,hMem,hReg,hIx,hCost⟩ := halfCutProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before halfCutProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before halfCutProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCut,hMem,hReg,hIx,hCost⟩

end NLAPolynomialHalfCutMachine
end
