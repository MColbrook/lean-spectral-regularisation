module

public import SpectralRegularisation.Implementation.RootComplexPairMixLoopWork
public import SpectralRegularisation.Implementation.RootComplexPairMixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

structure Output (s f : MachineState) extends RegisterFrame s f : Prop where
  count : f.indices 0=s.indices 0
  first : f.indices 15=s.indices 15
  second : f.indices 16=s.indices 16
  stride_eq : f.indices 17=s.indices 17
  position : f.indices 48500=s.indices 0
  memory_formula : f.memory=prefixMemory s.memory s.registers (s.indices 15) (s.indices 16) (s.indices 17) (s.indices 0)
  first_words : ∀i, i < s.indices 0 →
    cell f.memory (s.indices 15) (s.indices 17) i=
      mixFirst s.registers (cell s.memory (s.indices 15) (s.indices 17) i)
        (cell s.memory (s.indices 16) (s.indices 17) i)
  second_words : ∀i, i < s.indices 0 →
    cell f.memory (s.indices 16) (s.indices 17) i=
      mixSecond s.registers (cell s.memory (s.indices 15) (s.indices 17) i)
        (cell s.memory (s.indices 16) (s.indices 17) i)
  outside : ∀address,
    (∀i, i < s.indices 0 → ∀u, u < 2 → address ≠ s.indices 15+s.indices 17*i+u) →
    (∀i, i < s.indices 0 → ∀u, u < 2 → address ≠ s.indices 16+s.indices 17*i+u) →
    f.memory address=s.memory address

theorem mixProgram_correct (s : MachineState) (hpc : s.pc=0)
    (sep : CellSeparated (s.indices 0) (s.indices 15) (s.indices 16) (s.indices 17)) :
    ∃f,execute mixProgram (45*s.indices 0+3) s=some f ∧ Halted mixProgram f ∧ Output s f := by
  have hInit:=initialise_execute s hpc
  obtain ⟨f,he,hh,hMeta,hMem,hFrame⟩:=remaining_loop s.memory s.registers
    (s.indices 0) (s.indices 15) (s.indices 16) (s.indices 17) (s.indices 0) 0
    (initialisedMix s) rfl (by omega) (initialise_meta s) sep rfl (fun _ _ => rfl)
  have hFull : RegisterFrame s f:=(initialise_frame s).trans hFrame
  refine ⟨f,?_,hh,?_⟩
  · rw [show 45*s.indices 0+3=2+(45*s.indices 0+1) by omega,execute_add,hInit]
    exact he
  · refine ⟨hFull,hMeta.count,hMeta.first,hMeta.second,hMeta.stride_eq,hMeta.counter,hMem,?_,?_,?_⟩
    · intro i hi
      rw [hMem]
      exact (prefixMemory_written _ _ _ _ _ _ _ _ sep (by omega) hi).1
    · intro i hi
      rw [hMem]
      exact (prefixMemory_written _ _ _ _ _ _ _ _ sep (by omega) hi).2
    · intro address hA hB
      rw [hMem]
      exact prefixMemory_outside _ _ _ _ _ _ _ hA hB

theorem mixProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length)
    (sep : CellSeparated (s.indices 0) (s.indices 15) (s.indices 16) (s.indices 17)) :
    ∃f,execute (embedProgram before mixProgram after stop) (45*s.indices 0+3) s=some f ∧
      (embedProgram before mixProgram after stop)[f.pc]?=some stop ∧ Output s f := by
  obtain ⟨u,hr,hh,hout⟩:=mixProgram_correct {s with pc:=0} rfl sep
  have he:=embedProgram_execute before mixProgram after stop (45*s.indices 0+3) {s with pc:=0} u hr
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he
  refine ⟨relocateState before.length u,he,
    embedProgram_halt_target before mixProgram after stop u hh,?_⟩
  exact ⟨⟨hout.indices,hout.registers⟩,hout.count,hout.first,hout.second,hout.stride_eq,
    hout.position,hout.memory_formula,hout.first_words,hout.second_words,hout.outside⟩

end NLARootComplexPairMix
end
