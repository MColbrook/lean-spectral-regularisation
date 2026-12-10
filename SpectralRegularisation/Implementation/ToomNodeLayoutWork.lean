module

/- Actual charged local-arena setup for the single-call-site Toom controller. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section

namespace NLAToomNodeLayout

open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Input64 is n; input1001 is the active arena. Registers66/1000 and all
    global context survive this setup. Every literal/multiply/add is charged. -/
def layoutAssignments : List Assignment := [
  .literal 60 2, .mul 61 64 60, .add 62 1001 61,
  .mul 63 61 60, .add 70 1001 63,
  .literal 60 8, .mul 61 64 60, .add 71 1001 61,
  .literal 60 12, .mul 61 64 60, .add 72 1001 61,
  .literal 60 16, .mul 61 64 60, .add 73 1001 61,
  .literal 60 24, .mul 61 64 60, .add 74 1001 61,
  .literal 60 32, .mul 61 64 60, .add 75 1001 61,
  .literal 65 0]

/-- Return-address recomputation must preserve the popped rank index65. -/
def addressAssignments : List Assignment := layoutAssignments.take 20

theorem addressAssignments_length : addressAssignments.length = 20 := rfl

theorem addressAssignments_stage (s : MachineState) :
    (run addressAssignments s).indices 65 = s.indices 65 := by
  apply run_index_outside
  simp [addressAssignments,layoutAssignments,destination]

theorem layoutAssignments_length : layoutAssignments.length = 21 := rfl

theorem layout_destinations : ∀ a ∈ layoutAssignments,
    destination a ∈ [60,61,62,63,65,70,71,72,73,74,75] := by
  simp [layoutAssignments, destination]

theorem layout_values (s : MachineState) :
    (run layoutAssignments s).indices 62 = s.indices 1001 + 2 * s.indices 64 ∧
    (run layoutAssignments s).indices 70 = s.indices 1001 + 4 * s.indices 64 ∧
    (run layoutAssignments s).indices 71 = s.indices 1001 + 8 * s.indices 64 ∧
    (run layoutAssignments s).indices 72 = s.indices 1001 + 12 * s.indices 64 ∧
    (run layoutAssignments s).indices 73 = s.indices 1001 + 16 * s.indices 64 ∧
    (run layoutAssignments s).indices 74 = s.indices 1001 + 24 * s.indices 64 ∧
    (run layoutAssignments s).indices 75 = s.indices 1001 + 32 * s.indices 64 ∧
    (run layoutAssignments s).indices 65 = 0 := by
  simp [run, layoutAssignments, applyAssignment, destination, value, Nat.mul_comm]
  omega

theorem layout_frame (s : MachineState) (i : ℕ)
    (hi : i ∉ [60,61,62,63,65,70,71,72,73,74,75]) :
    (run layoutAssignments s).indices i = s.indices i := by
  apply run_index_outside
  intro a ha hEq
  exact hi (hEq ▸ layout_destinations a ha)

theorem layoutProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute (program layoutAssignments) 21 s = some (run layoutAssignments s) ∧
      Halted (program layoutAssignments) (run layoutAssignments s) ∧
      (run layoutAssignments s).pc = 21 ∧
      (run layoutAssignments s).memory = s.memory ∧
      (run layoutAssignments s).registers = s.registers := by
  obtain ⟨he, hh, hp⟩ := program_correct layoutAssignments s hpc
  exact ⟨he, hh, hp, run_memory _ _, run_reals _ _⟩

/-- Concrete real-word arena spans for a node n=k*d. The polynomial product
    slots have count2*d-1; all evaluation/product buffers are disjoint. -/
theorem node_arena_bounds (k d n : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : n = k*d) :
    2*n ≤ 4*n ∧
    4*n + 2*(2*n-1) ≤ 8*n ∧
    8*n + 2*(2*k-1)*d ≤ 12*n ∧
    12*n + 2*(2*k-1)*d ≤ 16*n ∧
    16*n + 2*(2*k-1)*(2*d-1) ≤ 24*n ∧
    24*n + 2*k ≤ 26*n ∧
    26*n ≤ 32*n ∧
    32*n + 64*d ≤ 64*n := by
  have hkPos : 0 < k := by omega
  have hN : 1 ≤ n := by rw [hn]; nlinarith
  have hK : k ≤ n := by rw [hn]; nlinarith
  have hChild : 2*d ≤ n := by rw [hn]; nlinarith
  have hNodes : 2*k-1 ≤ 2*k := Nat.sub_le _ _
  have hProduct : 2*d-1 ≤ 2*d := Nat.sub_le _ _
  have hEval : 2*(2*k-1)*d ≤ 4*n := by nlinarith
  have hProducts : 2*(2*k-1)*(2*d-1) ≤ 8*n := by
    have h := Nat.mul_le_mul hNodes hProduct
    nlinarith
  omega

end NLAToomNodeLayout
