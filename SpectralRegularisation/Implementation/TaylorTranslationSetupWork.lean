module

/- Charged center copies, raw metadata caching and derived Taylor buffers. -/
public import SpectralRegularisation.Implementation.TaylorTranslationProgramWork

@[expose] public section

noncomputable section
namespace NLATaylorTranslationSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLATaylorTranslationProgram

def copyState (s : MachineState) : MachineState :=
  {s with pc := 2,registers := Function.update (Function.update s.registers 10 (s.registers 0)) 11 (s.registers 1)}

def cacheResult (s : MachineState) : MachineState :=
  relocateState 2 (run cacheAssignments {copyState s with pc := 0})

def prepared (radix b : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (run assignments {s with pc := 0})

def workspaceEnd (radix N arena : ℕ) : ℕ := arena+8*N+NLAToomRootExecution.scratchWords radix N

theorem cacheProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute cacheProgram 15 s=some (cacheResult s) ∧ Halted cacheProgram (cacheResult s) ∧
      (cacheResult s).pc=15 := by
  have hCopy : execute cacheProgram 2 s=some (copyState s) := by
    simp [execute,step,cacheProgram,embedProgram,cachePrefix,copyState,hpc]
  obtain ⟨he,hh,hp⟩ := program_correct cacheAssignments {copyState s with pc := 0} rfl
  have hTrace := embedProgram_execute cachePrefix (program cacheAssignments) [] .halt
    cacheAssignments.length {copyState s with pc := 0} (run cacheAssignments {copyState s with pc := 0}) he
  have hStart : relocateState cachePrefix.length {copyState s with pc := 0}=copyState s := rfl
  rw [hStart] at hTrace
  have hHalt := embedProgram_halt_target cachePrefix (program cacheAssignments) [] .halt
    (run cacheAssignments {copyState s with pc := 0}) hh
  refine ⟨?_,hHalt,?_⟩
  · rw [show 15=2+cacheAssignments.length from rfl,execute_add,hCopy,Option.bind_some]
    exact hTrace
  · change 2+(run cacheAssignments {copyState s with pc := 0}).pc=15
    rw [run_pc]
    rfl

theorem cache_memory (s : MachineState) : (cacheResult s).memory=s.memory :=
  run_memory cacheAssignments {copyState s with pc := 0}

theorem cache_center (s : MachineState) :
    NLATaylorScalingMachine.center (cacheResult s)=⟨s.registers 0,s.registers 1⟩ := by
  have hR := run_reals cacheAssignments {copyState s with pc := 0}
  change NLATaylorScalingMachine.center (run cacheAssignments {copyState s with pc := 0})=_
  apply Complex.ext
  · change (run cacheAssignments {copyState s with pc := 0}).registers 10=s.registers 0
    rw [congrFun hR 10]
    simp [copyState]
  · change (run cacheAssignments {copyState s with pc := 0}).registers 11=s.registers 1
    rw [congrFun hR 11]
    simp [copyState]

theorem cache_values (N source arena : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena) :
    (cacheResult s).indices 3600=N ∧ (cacheResult s).indices 3601=source ∧
    (cacheResult s).indices 3602=arena ∧ (cacheResult s).indices 3603=0 ∧
    (cacheResult s).indices 3604=arena ∧ (cacheResult s).indices 3605=arena+2*N ∧
    (cacheResult s).indices 3606=arena+4*N ∧ (cacheResult s).indices 3607=arena+8*N ∧
    (cacheResult s).indices 0=N ∧ (cacheResult s).indices 15=source ∧
    (cacheResult s).indices 16=arena ∧ (cacheResult s).indices 17=arena+2*N := by
  simp [cacheResult,relocateState,copyState,cacheAssignments,run,applyAssignment,destination,value,
    hN,hSource,hArena,Nat.mul_comm]
  omega

theorem cache_high_indices (s : MachineState) :
    ∀ r, 3610 ≤ r → (cacheResult s).indices r=s.indices r := by
  intro r hr
  change (run cacheAssignments {copyState s with pc := 0}).indices r=({copyState s with pc := 0}).indices r
  exact run_index_outside cacheAssignments {copyState s with pc := 0} r (by
    simp [cacheAssignments,destination]
    omega)

theorem cache_high_registers (s : MachineState) :
    ∀ r, 32 ≤ r → (cacheResult s).registers r=s.registers r := by
  intro r hr
  have hR := run_reals cacheAssignments {copyState s with pc := 0}
  change (run cacheAssignments {copyState s with pc := 0}).registers r=s.registers r
  rw [congrFun hR r]
  simp [copyState,Function.update_of_ne (by omega : r≠10),Function.update_of_ne (by omega : r≠11)]

theorem setup_execution (radix b : ℕ) (assignments : List Assignment) (hb : b < 7)
    (hBlock : block radix b=call radix b (program assignments)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (translationProgram radix) (assignments.length+1) s=some (prepared radix b assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call radix b (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).memory=s.memory := run_memory assignments {s with pc := 0}

theorem setup_registers (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).registers=s.registers := run_reals assignments {s with pc := 0}

theorem setup_index (radix b r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hNot : ∀ a ∈ assignments, r≠destination a) :
    (prepared radix b assignments s).indices r=s.indices r :=
  run_index_outside assignments {s with pc := 0} r hNot

theorem product_values (N arena : ℕ) (s : MachineState)
    (hN : s.indices 3600=N) (hZero : s.indices 3603=0)
    (hF : s.indices 3604=arena) (hG : s.indices 3605=arena+2*N)
    (hProduct : s.indices 3606=arena+4*N) (hScratch : s.indices 3607=arena+8*N) :
    (run productAssignments s).indices 0=N ∧ (run productAssignments s).indices 15=arena ∧
    (run productAssignments s).indices 16=arena+2*N ∧ (run productAssignments s).indices 17=arena+4*N ∧
    (run productAssignments s).indices 18=arena+8*N := by
  simp [productAssignments,run,applyAssignment,destination,value,hN,hZero,hF,hG,hProduct,hScratch]

theorem descale_values (N source arena : ℕ) (s : MachineState)
    (hN : s.indices 3600=N) (hZero : s.indices 3603=0)
    (hSource : s.indices 3601=source) (hProduct : s.indices 3606=arena+4*N) :
    (run descaleAssignments s).indices 0=N ∧ (run descaleAssignments s).indices 15=arena+4*N ∧
    (run descaleAssignments s).indices 16=source := by
  simp [descaleAssignments,run,applyAssignment,destination,value,hN,hZero,hSource,hProduct]

theorem restore_values (N source arena : ℕ) (s : MachineState)
    (hN : s.indices 3600=N) (hZero : s.indices 3603=0)
    (hSource : s.indices 3601=source) (hArena : s.indices 3602=arena) :
    (run restoreAssignments s).indices 0=N ∧ (run restoreAssignments s).indices 15=source ∧
    (run restoreAssignments s).indices 17=arena := by
  simp [restoreAssignments,run,applyAssignment,destination,value,hN,hZero,hSource,hArena]

theorem setup_cache_frame (radix b : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments=productAssignments ∨ assignments=descaleAssignments ∨ assignments=restoreAssignments) :
    ∀ r, 3600 ≤ r → (prepared radix b assignments s).indices r=s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl|rfl <;> simp [productAssignments,descaleAssignments,restoreAssignments,destination] <;> omega

theorem workspaceEnd_formula (radix N arena : ℕ) : workspaceEnd radix N arena=arena+(8+67*radix)*N := by
  dsimp [workspaceEnd,NLAToomRootExecution.scratchWords]
  ring

end NLATaylorTranslationSetup
end
