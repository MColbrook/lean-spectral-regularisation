module

public import SpectralRegularisation.Implementation.SourceWordNegationWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceWordNegationCaller
open DeterministicSpectralRegularisation NLASourceWordNegation

theorem negateProgram_in_caller (before after : Program) (stop : Instruction)
    (count source output : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hCount : s.indices 0=count) (hSource : s.indices 15=source) (hOutput : s.indices 17=output)
    (hSeparate : output+count ≤ source ∨ source+count ≤ output) :
    ∃ ticks final, execute (embedProgram before negateProgram after stop) ticks s=some final ∧
      (embedProgram before negateProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+13 ∧ ticks ≤ 7*count+7 ∧
      (∀ i<count, final.memory (output+i) = -s.memory (source+i)) ∧
      (∀ x, x<output ∨ output+count ≤ x → final.memory x=s.memory x) ∧
      final.indices 0=count ∧ (∀ i, 7 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  obtain ⟨ticks,result,he,hh,hpResult,ht,hValue,hm,hFinalCount,hi,hr⟩ :=
    negateProgram_correct count source output input rfl hCount hSource hOutput hSeparate
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have heCaller := embedProgram_execute before negateProgram after stop ticks input result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before negateProgram after stop result hh,
    congrArg (before.length+·) hpResult,ht,hValue,hm,hFinalCount,hi,hr⟩

end NLASourceWordNegationCaller
