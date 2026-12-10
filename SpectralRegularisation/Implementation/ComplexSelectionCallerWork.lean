module

public import SpectralRegularisation.Implementation.ComplexSelectionExecutionWork

@[expose] public section

/-! Caller relocation of the actual complex-pair sorter, with all domains
and frames retained from its raw charged execution. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionExecution
open DeterministicSpectralRegularisation NLAComplexSelectionProgram
  NLAComplexSelectionMemory NLAComplexSelectionState NLAComplexSelectionMath

theorem Result.pc_transfer {initial final : MachineState} (h : Result initial final)
    (inputPC outputPC : ℕ) : Result {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.words,h.permutation,h.ordered,h.memory_frame,h.index_frame,h.real_frame⟩

theorem sortProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hp : initial.pc=before.length) :
    ∃ ticks final,execute (embedProgram before sortProgram after stop) ticks initial=some final ∧
      (embedProgram before sortProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+31 ∧
      ticks ≤ (8*initial.indices 96000+20)*initial.indices 96000+5 ∧ Result initial final := by
  obtain ⟨ticks,result,he,hh,hpc,hclock,hfinal⟩:=sortProgram_correct {initial with pc:=0} rfl
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute before sortProgram after stop ticks {initial with pc:=0} result he
  rw [hstart] at hembed
  exact ⟨ticks,relocateState before.length result,hembed,
    embedProgram_halt_target before _ after stop result hh,congrArg (before.length+·) hpc,hclock,
    ⟨hfinal.words,hfinal.permutation,hfinal.ordered,hfinal.memory_frame,hfinal.index_frame,hfinal.real_frame⟩⟩

end NLAComplexSelectionExecution
end
