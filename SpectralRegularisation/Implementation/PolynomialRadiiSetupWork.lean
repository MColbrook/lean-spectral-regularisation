module

/- Charged raw-input caches and derived disjoint endpoint-array layout. -/
public import SpectralRegularisation.Implementation.PolynomialRadiiProgramWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRadiiSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialRadiiProgram
open NLAHullRadiusArrayLoop

def prepared (radix b : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (run assignments {s with pc := 0})

def layoutInputs (m B N H : ℕ) : ArrayInputs where
  stackBase := H
  N := N
  m := m
  B := B
  workBase := H+2*(m+1)+2*m
  leftBase := H+2*(m+1)
  rightBase := H+2*(m+1)+m

theorem setup_execution (radix b : ℕ) (assignments : List Assignment) (hb : b < 4)
    (hBlock : block radix b = call radix b (program assignments)) (s : MachineState)
    (hpc : s.pc = address radix b) :
    execute (radiiProgram radix) (assignments.length+1) s = some (prepared radix b assignments s) := by
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc := 0} rfl
  exact execute_call radix b (program assignments) hb hBlock s _ hpc assignments.length he hh

theorem setup_memory (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).memory = s.memory := run_memory assignments {s with pc := 0}

theorem setup_registers (radix b : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b assignments s).registers = s.registers := run_reals assignments {s with pc := 0}

theorem setup_index (radix b r : ℕ) (assignments : List Assignment) (s : MachineState)
    (hNot : ∀ a ∈ assignments, r ≠ destination a) :
    (prepared radix b assignments s).indices r = s.indices r :=
  run_index_outside assignments {s with pc := 0} r hNot

theorem cache_values (m B source arena : ℕ) (s : MachineState)
    (hCount : s.indices 0 = m+1) (hSource : s.indices 15 = source)
    (hArena : s.indices 17 = arena) (hB : s.indices 197 = B) :
    (run cacheAssignments s).indices 3510 = m ∧
    (run cacheAssignments s).indices 3511 = arena ∧
    (run cacheAssignments s).indices 3512 = source ∧
    (run cacheAssignments s).indices 3509 = B ∧
    (run cacheAssignments s).indices 3513 = m+1 ∧
    (run cacheAssignments s).indices 3515 = 0 ∧
    (run cacheAssignments s).indices 3516 = 1 := by
  simp [run,cacheAssignments,applyAssignment,destination,value,hCount,hSource,hArena,hB]

theorem array_values (m B N H : ℕ) (s : MachineState)
    (hM : s.indices 3510 = m) (hB : s.indices 3509 = B) (hP : s.indices 3513 = m+1)
    (hZero : s.indices 3515 = 0) (hN : s.indices 3405 = N) (hH : s.indices 171 = H) :
    (run arrayAssignments s).indices 195 = (layoutInputs m B N H).m ∧
    (run arrayAssignments s).indices 197 = (layoutInputs m B N H).B ∧
    (run arrayAssignments s).indices 190 = (layoutInputs m B N H).N ∧
    (run arrayAssignments s).indices 198 = (layoutInputs m B N H).leftBase ∧
    (run arrayAssignments s).indices 199 = (layoutInputs m B N H).rightBase ∧
    (run arrayAssignments s).indices 196 = (layoutInputs m B N H).workBase ∧
    (run arrayAssignments s).indices 3518 = (layoutInputs m B N H).leftBase ∧
    (run arrayAssignments s).indices 3519 = (layoutInputs m B N H).rightBase ∧
    (run arrayAssignments s).indices 3520 = (layoutInputs m B N H).workBase := by
  simp [run,arrayAssignments,applyAssignment,destination,value,hM,hB,hP,hZero,hN,hH,
    layoutInputs,two_mul,Nat.add_assoc]

theorem layout_properties (m B N H count : ℕ) (hCount : count ≤ m+1) :
    HullLayout (layoutInputs m B N H) count ∧
    Separate (layoutInputs m B N H).leftBase m (layoutInputs m B N H).rightBase m ∧
    (layoutInputs m B N H).leftBase+m ≤ (layoutInputs m B N H).workBase ∧
    (layoutInputs m B N H).rightBase+m ≤ (layoutInputs m B N H).workBase := by
  dsimp only [HullLayout,Separate,layoutInputs]
  refine ⟨⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩,Or.inl (by omega),by omega,by omega⟩

theorem setup_high_frame (radix b : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments = cacheAssignments ∨ assignments = arrayAssignments) :
    ∀ r, 3521 ≤ r → (prepared radix b assignments s).indices r = s.indices r := by
  intro r hr
  apply setup_index
  rcases hWhich with rfl|rfl <;> simp [cacheAssignments,arrayAssignments,destination] <;> omega

end NLAPolynomialRadiiSetup
end
