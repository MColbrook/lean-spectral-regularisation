module

/- Executed raw input caching and argument setup for the fixed derivative
   program. Every dimension and address is computed by the listed assignments. -/
public import SpectralRegularisation.Implementation.HighDerivativeProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLAHighDerivativeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAHighDerivativeProgram

def zeroState (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 0 0) 1 0}

def cacheResult (s : MachineState) : MachineState :=
  relocateState 2 (run cacheAssignments {zeroState s with pc:=0})

def cacheReady (s : MachineState) : MachineState := returned 0 (cacheResult {s with pc:=0})

def prepared (b : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  returned b (run assignments {s with pc:=0})

def outputBase (m arena : ℕ) : ℕ := arena+4*(m+1)
def workspaceEnd (m arena : ℕ) : ℕ := arena+6*(m+1)
def clock (m l : ℕ) : ℕ := 28*(m+1)+46*(m-l+1)+75

structure Caches (N l source arena : ℕ) (s : MachineState) : Prop where
  zero : s.indices 4304=0
  one : s.indices 4305=1
  two : s.indices 4306=2
  count : s.indices 4300=N
  order : s.indices 4301=l
  source_eq : s.indices 4302=source
  arena_eq : s.indices 4303=arena
  words : s.indices 4307=2*N
  weighted : s.indices 4308=arena
  exponential : s.indices 4309=arena+2*N
  output : s.indices 4310=arena+4*N
  finish : s.indices 4313=arena+6*N
  resultCount : s.indices 4312=N-l
  resultDegree : s.indices 4311=N-l-1

theorem cacheProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute cacheProgram 18 s=some (cacheResult s) ∧ Halted cacheProgram (cacheResult s) ∧
      (cacheResult s).pc=18 := by
  have hPrefix : execute cacheProgram 2 s=some (zeroState s) := by
    simp [execute,step,cacheProgram,embedProgram,cachePrefix,zeroState,hpc]
  obtain ⟨he,hh,hp⟩ := program_correct cacheAssignments {zeroState s with pc:=0} rfl
  have hTrace := embedProgram_execute cachePrefix (program cacheAssignments) [] .halt cacheAssignments.length
    {zeroState s with pc:=0} (run cacheAssignments {zeroState s with pc:=0}) he
  have hStart : relocateState cachePrefix.length {zeroState s with pc:=0}=zeroState s := rfl
  rw [hStart] at hTrace
  have hHalt := embedProgram_halt_target cachePrefix (program cacheAssignments) [] .halt
    (run cacheAssignments {zeroState s with pc:=0}) hh
  refine ⟨?_,hHalt,?_⟩
  · rw [show 18=2+cacheAssignments.length from rfl,execute_add,hPrefix,Option.bind_some]
    exact hTrace
  · change 2+(run cacheAssignments {zeroState s with pc:=0}).pc=18
    rw [run_pc]
    rfl

theorem cache_call (s : MachineState) (hpc : s.pc=address 0) :
    execute derivativeProgram 19 s=some (cacheReady s) := by
  obtain ⟨he,hh,hp⟩ := cacheProgram_correct {s with pc:=0} rfl
  exact execute_call 0 cacheProgram (by decide) rfl s (cacheResult {s with pc:=0}) hpc 18 he hh

theorem setup_call (b : ℕ) (assignments : List Assignment) (hb : b<7)
    (hBlock : block b=call b (program assignments)) (s : MachineState) (hpc : s.pc=address b) :
    execute derivativeProgram (assignments.length+1) s=some (prepared b assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc:=0} rfl
  exact execute_call b (program assignments) hb hBlock s (run assignments {s with pc:=0}) hpc assignments.length he hh

theorem cache_values (N l source arena : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hl : s.indices 1=l)
    (hSource : s.indices 15=source) (hArena : s.indices 17=arena) :
    Caches N l source arena (cacheReady s) := by
  constructor <;>
    simp [cacheReady,returned,cacheResult,zeroState,relocateState,cacheAssignments,
      run,applyAssignment,destination,value,hN,hl,hSource,hArena,Nat.mul_comm] <;> omega

theorem cache_memory (s : MachineState) : (cacheReady s).memory=s.memory :=
  run_memory cacheAssignments {zeroState {s with pc:=0} with pc:=0}

theorem cache_high_indices (s : MachineState) :
    ∀ i, 4320 ≤ i → (cacheReady s).indices i=s.indices i := by
  intro i hi
  change (run cacheAssignments {zeroState {s with pc:=0} with pc:=0}).indices i=
    ({zeroState {s with pc:=0} with pc:=0}:MachineState).indices i
  apply run_index_outside
  intro a ha
  have hBound : ∀ a∈cacheAssignments, destination a<4320 := by decide
  have h := hBound a ha
  omega

theorem cache_high_registers (s : MachineState) :
    ∀ i, 2 ≤ i → (cacheReady s).registers i=s.registers i := by
  intro i hi
  have h := congrFun (run_reals cacheAssignments {zeroState {s with pc:=0} with pc:=0}) i
  change (cacheReady s).registers i=(zeroState {s with pc:=0}).registers i at h
  exact h.trans (by simp [zeroState,Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠1)])

theorem prepared_memory (b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared b assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_registers (b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared b assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_high (b : ℕ) (assignments : List Assignment) (s : MachineState)
    (hBound : ∀ a∈assignments, destination a<4300) :
    ∀ i, 4300 ≤ i → (prepared b assignments s).indices i=s.indices i := by
  intro i hi
  apply run_index_outside
  intro a ha
  have h := hBound a ha
  omega

theorem Caches.transfer (N l source arena : ℕ) {s t : MachineState}
    (h : Caches N l source arena s) (hFrame : ∀ i, 4300 ≤ i → t.indices i=s.indices i) :
    Caches N l source arena t := by
  exact ⟨(hFrame 4304 (by decide)).trans h.zero,(hFrame 4305 (by decide)).trans h.one,
    (hFrame 4306 (by decide)).trans h.two,(hFrame 4300 (by decide)).trans h.count,
    (hFrame 4301 (by decide)).trans h.order,(hFrame 4302 (by decide)).trans h.source_eq,
    (hFrame 4303 (by decide)).trans h.arena_eq,(hFrame 4307 (by decide)).trans h.words,
    (hFrame 4308 (by decide)).trans h.weighted,(hFrame 4309 (by decide)).trans h.exponential,
    (hFrame 4310 (by decide)).trans h.output,(hFrame 4313 (by decide)).trans h.finish,
    (hFrame 4312 (by decide)).trans h.resultCount,(hFrame 4311 (by decide)).trans h.resultDegree⟩

theorem descale_arguments (N l source arena : ℕ) (s : MachineState) (h : Caches N l source arena s) :
    (prepared 2 descaleAssignments s).indices 0=N-l ∧
      (prepared 2 descaleAssignments s).indices 15=arena ∧
      (prepared 2 descaleAssignments s).indices 16=arena+4*N := by
  simp [prepared,returned,descaleAssignments,run,applyAssignment,destination,value,h.zero,h.resultCount,h.weighted,h.output]

theorem normalization_arguments (N l source arena : ℕ) (s : MachineState) (h : Caches N l source arena s) :
    (prepared 4 normalizationAssignments s).indices 0=N-l ∧
      (prepared 4 normalizationAssignments s).indices 15=arena+4*N := by
  simp [prepared,returned,normalizationAssignments,run,applyAssignment,destination,value,h.zero,h.resultCount,h.output]

theorem return_arguments (N l source arena : ℕ) (s : MachineState) (h : Caches N l source arena s) :
    (prepared 6 returnAssignments s).indices 0=N-l ∧
      (prepared 6 returnAssignments s).indices 15=arena+4*N ∧
      (prepared 6 returnAssignments s).indices 17=arena+6*N ∧
      (prepared 6 returnAssignments s).indices 1=N-l-1 := by
  simp [prepared,returned,returnAssignments,run,applyAssignment,destination,value,
    h.zero,h.resultCount,h.output,h.finish,h.resultDegree]

end NLAHighDerivativeSetup
end
