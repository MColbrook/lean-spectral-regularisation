module

/- Charged B caching/restoration and exact workspace union for the full
   Taylor-to-distance-interval program. -/
public import SpectralRegularisation.Implementation.TranslatedRadiiProgramWork

@[expose] public section

noncomputable section
namespace NLATranslatedRadiiSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLATranslatedRadiiProgram

def prepared (radix b : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (run assignments {s with pc := 0})

def clock (radix m B : ℕ) : ℕ :=
  NLATaylorTranslationExecution.clock radix m+NLAPolynomialRadiiExecution.clock radix m B+7

def workspaceEnd (radix m B arena : ℕ) : ℕ :=
  max (NLATaylorTranslationSetup.workspaceEnd radix (m+1) arena)
    ((NLAPolynomialRadiiExecution.outputLayout radix m B arena).workBase+Nat.clog 2 (B+9)+1)

theorem setup_execution (radix b : ℕ) (assignments : List Assignment) (hb : b < 4)
    (hBlock : block radix b=call radix b (program assignments)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (translatedRadiiProgram radix) (assignments.length+1) s=some (prepared radix b assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call radix b (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).memory=s.memory := run_memory assignments {s with pc := 0}

theorem setup_registers (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).registers=s.registers := run_reals assignments {s with pc := 0}

theorem cache_values (radix N B source arena : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hB : s.indices 197=B) :
    (prepared radix 0 cacheAssignments s).indices 0=N ∧
    (prepared radix 0 cacheAssignments s).indices 15=source ∧
    (prepared radix 0 cacheAssignments s).indices 17=arena ∧
    (prepared radix 0 cacheAssignments s).indices 4000=B ∧
    (prepared radix 0 cacheAssignments s).indices 4001=0 := by
  simp [prepared,returned,cacheAssignments,run,applyAssignment,destination,value,hN,hSource,hArena,hB]

theorem restore_values (radix N B source arena : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hB : s.indices 4000=B) (hZero : s.indices 4001=0) :
    (prepared radix 2 restoreAssignments s).indices 0=N ∧
    (prepared radix 2 restoreAssignments s).indices 15=source ∧
    (prepared radix 2 restoreAssignments s).indices 17=arena ∧
    (prepared radix 2 restoreAssignments s).indices 197=B := by
  simp [prepared,returned,restoreAssignments,run,applyAssignment,destination,value,hN,hSource,hArena,hB,hZero]

theorem setup_high_frame (radix b : ℕ) (assignments : List Assignment) (s : MachineState)
    (hAssignments : assignments=cacheAssignments ∨ assignments=restoreAssignments) :
    ∀ r, 4002 ≤ r → (prepared radix b assignments s).indices r=s.indices r := by
  intro r hr
  change (run assignments {s with pc := 0}).indices r=({s with pc := 0}).indices r
  apply run_index_outside
  rcases hAssignments with rfl | rfl <;> simp [cacheAssignments,restoreAssignments,destination] <;> omega

theorem taylor_workspace_le (radix m B arena : ℕ) :
    NLATaylorTranslationSetup.workspaceEnd radix (m+1) arena ≤ workspaceEnd radix m B arena :=
  Nat.le_max_left _ _

theorem radii_workspace_le (radix m B arena : ℕ) :
    (NLAPolynomialRadiiExecution.outputLayout radix m B arena).workBase+Nat.clog 2 (B+9)+1 ≤
      workspaceEnd radix m B arena := Nat.le_max_right _ _

end NLATranslatedRadiiSetup
end
