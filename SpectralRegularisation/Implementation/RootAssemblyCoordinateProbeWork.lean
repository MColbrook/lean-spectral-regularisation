module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateTrialWork

@[expose] public section

noncomputable section

namespace NLARootAssemblyCoordinateProbe
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram

/-- A standalone projection pass starts at the old gather entry and halts
before normalization. Its interior contains the verified gather/CGS kernels at
their original program counters. -/
def trialBlock : ℕ → Program
  | 0 => [.copy 0 0 (address 2)] ++ List.replicate 32 .halt
  | 10 => [.halt]
  | k => block k

def probeProgram : Program := (List.range 11).flatMap trialBlock
def prior (b : ℕ) : Program := ((List.range 11).take b).flatMap trialBlock
def later (b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap trialBlock

theorem split_program (b : ℕ) (hb : b<11) : probeProgram=prior b++trialBlock b++later b := by
  interval_cases b <;> simp [probeProgram,prior,later,List.range_succ,List.append_assoc]

theorem prior_length (b : ℕ) (hb : b≤10) : (prior b).length=address b := by
  interval_cases b <;> simp [prior,address,List.range_succ,trialBlock,block_length,blockLengths]

theorem embedded_call (b next : ℕ) (kernel : Program) (hb : 0<b ∧ b<10)
    (hBlock : block b=call b next kernel) :
    probeProgram=embedProgram (prior b) kernel (later b) (.copy 0 0 (address next)) := by
  have eq : trialBlock b=block b := by obtain ⟨h0,h10⟩ := hb; interval_cases b <;> rfl
  rw [split_program b (by omega),eq,hBlock]
  simp only [call,embedProgram,prior_length b (by omega)]

/-- Reused block embedding proof from RootSeedPhysicalGramProgramWork. -/
theorem probe_call (b next : ℕ) (kernel : Program) (hb : 0<b ∧ b<10)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute probeProgram (ticks+1) initial=some (callResult b next result) := by
  let start : MachineState := {initial with pc:=0}
  have hStart : relocateState (prior b).length start=initial := by
    rw [prior_length b (by omega)]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun := embedProgram_execute (prior b) kernel (later b) (.copy 0 0 (address next)) ticks start result he
  rw [←embedded_call b next kernel hb hBlock,hStart] at hRun
  have hFetch := embedProgram_halt_target (prior b) kernel (later b) (.copy 0 0 (address next)) result hh
  rw [←embedded_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,prior_length b (by omega)] using
    NLAToomDFSController.copy_self_execute probeProgram (relocateState (prior b).length result) (address next) hFetch

theorem probe_guard (b left right yes no : ℕ) (hb : 0<b ∧ b<10)
    (hBlock : block b=[.indexBranchLT left right yes no]) (s : MachineState) (hp : s.pc=address b) :
    execute probeProgram 1 s=some {s with pc:=if s.indices left<s.indices right then yes else no} := by
  have eq : trialBlock b=block b := by obtain ⟨h0,h10⟩ := hb; interval_cases b <;> rfl
  have fetch : probeProgram[s.pc]?=some (.indexBranchLT left right yes no) := by
    rw [hp,split_program b (by omega),eq,hBlock,←prior_length b (by omega)]
    simpa only [List.append_assoc,List.singleton_append] using instruction_at_prefix (prior b) (later b) (.indexBranchLT left right yes no)
  simp [execute,step,fetch]

theorem probe_column_guard (s : MachineState) (hp : s.pc=address 3) :
    execute probeProgram 1 s=some {s with pc:=if s.indices 92023<s.indices 92000 then address 4 else address 5} :=
  probe_guard 3 _ _ _ _ (by decide) rfl s hp

theorem probe_inner_guard (s : MachineState) (hp : s.pc=address 6) :
    execute probeProgram 1 s=some {s with pc:=if s.indices 92011<s.indices 92010 then address 7 else address 10} :=
  probe_guard 6 _ _ _ _ (by decide) rfl s hp

theorem probe_enter (s : MachineState) (hp : s.pc=0) :
    execute probeProgram 1 s=some {s with pc:=address 2} := by
  have fetch : probeProgram[s.pc]?=some (.copy 0 0 (address 2)) := by rw [hp]; decide
  exact NLAToomDFSController.copy_self_execute probeProgram s _ fetch

theorem probe_halted (s : MachineState) (hp : s.pc=address 10) : Halted probeProgram s := by
  have h:= instruction_at_prefix (prior 10) (later 10) .halt
  rw [prior_length 10 (by decide)] at h
  simpa only [Halted,hp,split_program 10 (by decide),trialBlock,List.append_assoc,List.singleton_append] using h

end NLARootAssemblyCoordinateProbe
end
