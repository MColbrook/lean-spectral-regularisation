module

/- Counted raw-input caching, center preservation and derived query buffers. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiProgramWork

@[expose] public section

noncomputable section
namespace NLAReadOnlyRadiiSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAReadOnlyRadiiProgram

def copyState (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 250 (s.registers 0)) 251 (s.registers 1)}

def cacheResult (s : MachineState) : MachineState :=
  relocateState 2 (run cacheAssignments {copyState s with pc:=0})

def centerState (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 0 (s.registers 250)) 1 (s.registers 251)}

def centerResult (assignments : List Assignment) (s : MachineState) : MachineState :=
  relocateState 2 (run assignments {centerState s with pc:=0})

def prepared (radix b : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (centerResult assignments s)

def workspaceEnd (radix m B arena : ℕ) : ℕ :=
  NLATranslatedRadiiSetup.workspaceEnd radix m B (arena+2*(m+1))

def clock (radix m B : ℕ) : ℕ := NLATranslatedRadiiSetup.clock radix m B+19*(m+1)+58

theorem cacheProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute cacheProgram 14 s=some (cacheResult s) ∧ Halted cacheProgram (cacheResult s) ∧
      (cacheResult s).pc=14 := by
  have hCopy : execute cacheProgram 2 s=some (copyState s) := by
    simp [execute,step,cacheProgram,embedProgram,cachePrefix,copyState,hpc]
  obtain ⟨he,hh,hp⟩ := program_correct cacheAssignments {copyState s with pc:=0} rfl
  have hTrace := embedProgram_execute cachePrefix (program cacheAssignments) [] .halt cacheAssignments.length
    {copyState s with pc:=0} (run cacheAssignments {copyState s with pc:=0}) he
  have hStart : relocateState cachePrefix.length {copyState s with pc:=0}=copyState s := rfl
  rw [hStart] at hTrace
  have hHalt := embedProgram_halt_target cachePrefix (program cacheAssignments) [] .halt
    (run cacheAssignments {copyState s with pc:=0}) hh
  refine ⟨?_,hHalt,?_⟩
  · rw [show 14=2+cacheAssignments.length from rfl,execute_add,hCopy,Option.bind_some]
    exact hTrace
  · change 2+(run cacheAssignments {copyState s with pc:=0}).pc=14
    rw [run_pc]
    rfl

theorem centerProgram_correct (assignments : List Assignment) (s : MachineState) (hpc : s.pc=0) :
    execute (centerProgram assignments) (2+assignments.length) s=some (centerResult assignments s) ∧
      Halted (centerProgram assignments) (centerResult assignments s) ∧
      (centerResult assignments s).pc=2+assignments.length := by
  have hCopy : execute (centerProgram assignments) 2 s=some (centerState s) := by
    simp [execute,step,centerProgram,embedProgram,centerPrefix,centerState,hpc]
  obtain ⟨he,hh,hp⟩ := program_correct assignments {centerState s with pc:=0} rfl
  have hTrace := embedProgram_execute centerPrefix (program assignments) [] .halt assignments.length
    {centerState s with pc:=0} (run assignments {centerState s with pc:=0}) he
  have hStart : relocateState centerPrefix.length {centerState s with pc:=0}=centerState s := rfl
  rw [hStart] at hTrace
  have hHalt := embedProgram_halt_target centerPrefix (program assignments) [] .halt
    (run assignments {centerState s with pc:=0}) hh
  refine ⟨?_,hHalt,?_⟩
  · rw [execute_add,hCopy,Option.bind_some]
    exact hTrace
  · change 2+(run assignments {centerState s with pc:=0}).pc=2+assignments.length
    rw [run_pc]
    simp

theorem cache_memory (s : MachineState) : (cacheResult s).memory=s.memory :=
  run_memory cacheAssignments {copyState s with pc:=0}

theorem center_memory (assignments : List Assignment) (s : MachineState) :
    (centerResult assignments s).memory=s.memory := run_memory assignments {centerState s with pc:=0}

theorem cache_values (N source arena B : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hB : s.indices 197=B) :
    (cacheResult s).indices 4200=N ∧ (cacheResult s).indices 4201=source ∧
    (cacheResult s).indices 4202=arena ∧ (cacheResult s).indices 4203=arena ∧
    (cacheResult s).indices 4204=arena+2*N ∧ (cacheResult s).indices 4205=B ∧
    (cacheResult s).indices 4206=0 ∧ (cacheResult s).indices 4207=2 ∧ (cacheResult s).indices 4208=2*N ∧
    (cacheResult s).indices 0=N ∧ (cacheResult s).indices 1=N ∧
    (cacheResult s).indices 16=source ∧ (cacheResult s).indices 17=arena := by
  simp [cacheResult,copyState,relocateState,cacheAssignments,run,applyAssignment,destination,value,
    hN,hSource,hArena,hB,Nat.mul_comm]

theorem cache_center (s : MachineState) :
    (cacheResult s).registers 250=s.registers 0 ∧ (cacheResult s).registers 251=s.registers 1 := by
  have hR := run_reals cacheAssignments {copyState s with pc:=0}
  constructor
  · change (run cacheAssignments {copyState s with pc:=0}).registers 250=s.registers 0
    rw [congrFun hR 250]
    simp [copyState]
  · change (run cacheAssignments {copyState s with pc:=0}).registers 251=s.registers 1
    rw [congrFun hR 251]
    simp [copyState]

theorem cache_high_indices (s : MachineState) :
    ∀ r, 4210 ≤ r → (cacheResult s).indices r=s.indices r := by
  intro r hr
  change (run cacheAssignments {copyState s with pc:=0}).indices r=({copyState s with pc:=0}).indices r
  apply run_index_outside
  simp [cacheAssignments,destination]
  omega

theorem cache_high_registers (s : MachineState) :
    ∀ r, 252 ≤ r → (cacheResult s).registers r=s.registers r := by
  intro r hr
  have hR := run_reals cacheAssignments {copyState s with pc:=0}
  change (run cacheAssignments {copyState s with pc:=0}).registers r=s.registers r
  rw [congrFun hR r]
  simp [copyState,Function.update_of_ne (by omega : r≠250),Function.update_of_ne (by omega : r≠251)]

theorem center_registers (assignments : List Assignment) (s : MachineState) :
    (centerResult assignments s).registers 0=s.registers 250 ∧
    (centerResult assignments s).registers 1=s.registers 251 ∧
    (∀ r, 2 ≤ r → (centerResult assignments s).registers r=s.registers r) := by
  have hR := run_reals assignments {centerState s with pc:=0}
  change (run assignments {centerState s with pc:=0}).registers 0=_ ∧
    (run assignments {centerState s with pc:=0}).registers 1=_ ∧ _
  rw [hR]
  refine ⟨by simp [centerState],by simp [centerState],?_⟩
  intro r hr
  change (run assignments {centerState s with pc:=0}).registers r=s.registers r
  rw [congrFun hR r]
  simp [centerState,Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1)]

theorem center_index_outside (assignments : List Assignment) (s : MachineState) (r : ℕ)
    (hr : ∀ a ∈ assignments, r≠destination a) :
    (centerResult assignments s).indices r=s.indices r := run_index_outside assignments {centerState s with pc:=0} r hr

theorem query_values (s : MachineState) (hZero : s.indices 4206=0) :
    (centerResult queryAssignments s).indices 0=s.indices 4200 ∧
    (centerResult queryAssignments s).indices 15=s.indices 4203 ∧
    (centerResult queryAssignments s).indices 17=s.indices 4204 ∧
    (centerResult queryAssignments s).indices 197=s.indices 4205 := by
  simp [centerResult,centerState,relocateState,queryAssignments,run,applyAssignment,destination,value,hZero]

theorem restore_values (s : MachineState) (hZero : s.indices 4206=0) :
    (centerResult restoreAssignments s).indices 0=s.indices 4200 ∧
    (centerResult restoreAssignments s).indices 15=s.indices 4201 ∧
    (centerResult restoreAssignments s).indices 17=s.indices 4202 ∧
    (centerResult restoreAssignments s).indices 197=s.indices 4205 := by
  simp [centerResult,centerState,relocateState,restoreAssignments,run,applyAssignment,destination,value,hZero]

end NLAReadOnlyRadiiSetup
end
