module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! One charged ordinary jump between two fixed programs. The trace premises
are only a local composition interface; concrete recovery clients derive
both traces from their original words. No new instruction or oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryStageSequence
open DeterministicSpectralRegularisation

def firstPrefix (first : Program) : Program :=
  first.map (relocateInstruction 0 (.copy 0 0 first.length))

def sequenceProgram (first second : Program) : Program :=
  embedProgram (firstPrefix first) second [] .halt

def afterFirst (first second : Program) : Program :=
  second.map (relocateInstruction first.length .halt)

theorem firstPrefix_length (first : Program) : (firstPrefix first).length=first.length := by
  simp [firstPrefix]

theorem as_first_embed (first second : Program) :
    sequenceProgram first second=embedProgram [] first (afterFirst first second)
      (.copy 0 0 first.length) := by
  simp only [sequenceProgram,embedProgram,firstPrefix_length,List.length_nil,List.append_nil,List.nil_append]
  rfl

theorem as_second_embed (first second : Program) :
    sequenceProgram first second=embedProgram (firstPrefix first) second [] .halt := by rfl

theorem first_jump (first second : Program) (s : MachineState) (hh : Halted first s) :
    execute (sequenceProgram first second) 1 s=some {s with pc:=first.length} := by
  have hf:=embedProgram_halt_target [] first (afterFirst first second) (.copy 0 0 first.length) s hh
  rw [←as_first_embed] at hf
  simp only [List.length_nil,relocateState,Nat.zero_add] at hf
  simp [execute,step,hf]

theorem relocate_reset (offset : ℕ) (s : MachineState) :
    relocateState offset {s with pc:=0}={s with pc:=offset} := by rfl

theorem execute_sequence (first second : Program) (s middle final : MachineState)
    (t u : ℕ) (hFirst : execute first t s=some middle) (hhFirst : Halted first middle)
    (hSecond : execute second u {middle with pc:=0}=some final) :
    execute (sequenceProgram first second) (t+1+u) s=some (relocateState first.length final) := by
  have he:=embedProgram_execute [] first (afterFirst first second) (.copy 0 0 first.length) t s middle hFirst
  rw [←as_first_embed] at he
  simp only [List.length_nil,relocateState,Nat.zero_add] at he
  have hj:=first_jump first second middle hhFirst
  have hp:=NLAScalarTrialSelector.execute_trans _ t 1 s middle _ he hj
  have hs:=embedProgram_execute (firstPrefix first) second [] .halt u {middle with pc:=0} final hSecond
  rw [firstPrefix_length,relocate_reset] at hs
  exact NLAScalarTrialSelector.execute_trans _ (t+1) u s _ _ hp hs

theorem halted_sequence (first second : Program) (s : MachineState) (hh : Halted second s) :
    Halted (sequenceProgram first second) (relocateState first.length s) := by
  have h:=embedProgram_halt_target (firstPrefix first) second [] .halt s hh
  simpa only [Halted,firstPrefix_length,sequenceProgram] using h

end NLABalancedRecoveryStageSequence
end
