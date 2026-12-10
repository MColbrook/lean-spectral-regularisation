module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellCorrectWork
public import SpectralRegularisation.Implementation.FastL1TopTwoQueryCorrectWork
public import SpectralRegularisation.Implementation.FastL1TopTwoPointFramesWork

@[expose] public section

/-! Actual fixed-code node operations embedded in arbitrary caller code.
Point value/label casts and every external metadata word are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCaller
open DeterministicSpectralRegularisation NLAFastL1TopTwo NLAFastL1TopTwoCellData
  NLAFastL1TopTwoCellMachine NLAFastL1TopTwoCellCorrect NLAFastL1TopTwoQueryMachine
  NLAFastL1TopTwoQueryCorrect NLAFastL1TopTwoPointFrames

theorem update_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (base : ℕ) (f : ℕ → ℝ) (j : ℕ)
    (first second : Option ℕ) (hB : s.indices 114410=base)
    (hV : s.registers 6=f j) (hL : s.registers 7=(j:ℝ))
    (hData : Cell s.memory base f first second) :
    ∃ ticks final,execute (embedProgram before updateProgram after stop) ticks s=some final ∧
      (embedProgram before updateProgram after stop)[final.pc]?=some stop ∧
      Cell final.memory base f (insertBest f j first second).1 (insertBest f j first second).2 ∧
      (∀ a,a<base+3 ∨ base+9 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114411 ∨ 114419 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=s.registers i) ∧
      final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 ∧ ticks ≤ 25 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hDataFinal,hOut,hI,hR,ht⟩:=
    updateProgram_correct initial rfl base f j first second hB hV hL hData
  have hPoint:=update_execution_point initial result t he
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before updateProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before updateProgram after stop result hh,
    hDataFinal,hOut,hI,hR,hPoint.1,hPoint.2,ht⟩

theorem query_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) (base : ℕ) (f : ℕ → ℝ) (q : ℕ)
    (first second : Option ℕ) (hB : s.indices 114410=base)
    (hQ : s.registers 7=(q:ℝ)) (hData : Cell s.memory base f first second) :
    ∃ ticks final,execute (embedProgram before queryProgram after stop) ticks s=some final ∧
      (embedProgram before queryProgram after stop)[final.pc]?=some stop ∧
      Value final f (without first second q) ∧ final.memory=s.memory ∧
      (∀ i,i<114421 ∨ 114429 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,12 ≤ i → final.registers i=s.registers i) ∧
      final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 ∧ ticks ≤ 18 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hValue,hMem,hI,hR,ht⟩:=
    queryProgram_correct initial rfl base f q first second hB hQ hData
  have hPoint:=query_execution_point initial result t he
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before queryProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before queryProgram after stop result hh,
    hValue,hMem,hI,hR,hPoint.1,hPoint.2,ht⟩

end NLAFastL1TopTwoCaller
end
