module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.PrecisionRunEnd
open DeterministicSpectralRegularisation

/-- A fixed read-only scan of three-word sorted reference records. It stops
at the first changed precision key or the end, retaining the cursor. -/
def scan : Program := [
  .indexBranchLT 180000 180001 1 6,
  .indexMul 180005 180000 180004 2,
  .indexAdd 180005 180002 180005 3,
  .read 180001 180005 4,
  .branchEQ 180001 180000 5 6,
  .indexAdd 180000 180000 180003 0,
  .halt]

structure Config (N source : ℕ) (key : ℝ) (s : MachineState) : Prop where
  count : s.indices 180001 = N
  source : s.indices 180002 = source
  one : s.indices 180003 = 1
  three : s.indices 180004 = 3
  key : s.registers 180000 = key

def advance (s : MachineState) : MachineState :=
  {s with
    pc := 0
    indices := Function.update (Function.update s.indices 180005
      (s.indices 180002 + s.indices 180000 * s.indices 180004)) 180000
        (s.indices 180000 + s.indices 180003)
    registers := Function.update s.registers 180001
      (s.memory (s.indices 180002 + s.indices 180000 * s.indices 180004))}

theorem advance_config {N source : ℕ} {key : ℝ} {s : MachineState} (h : Config N source key s) :
    Config N source key (advance s) := by
  rcases h with ⟨count,src,one,three,key⟩
  constructor <;> simp [advance, count, src, one, three, key]

theorem advance_cursor {N source i : ℕ} {key : ℝ} {s : MachineState}
    (h : Config N source key s) (cursor : s.indices 180000 = i) :
    (advance s).indices 180000 = i+1 := by simp [advance, cursor, h.one]

theorem equal_step {N source i : ℕ} {key : ℝ} {s : MachineState}
    (h : Config N source key s) (pc : s.pc = 0) (cursor : s.indices 180000 = i)
    (inside : i < N) (same : s.memory (source + 3*i) = key) :
    execute scan 6 s = some (advance s) := by
  have same' : s.memory (source + i*3) = key := by simpa only [Nat.mul_comm] using same
  simp [execute, step, scan, advance, pc, h.count, h.source, h.one, h.three,
    h.key, cursor, inside, same']

def exited (s : MachineState) : MachineState := {s with pc := 6}

def peeked (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update s.indices 180005
      (s.indices 180002 + s.indices 180000 * s.indices 180004)
    registers := Function.update s.registers 180001
      (s.memory (s.indices 180002 + s.indices 180000 * s.indices 180004))}

theorem exit_at_end {N source i : ℕ} {key : ℝ} {s : MachineState}
    (h : Config N source key s) (pc : s.pc = 0) (cursor : s.indices 180000 = i) (outside : N ≤ i) :
    execute scan 1 s = some (exited s) ∧ Halted scan (exited s) := by
  simp [execute, step, scan, exited, pc, h.count, cursor, not_lt.mpr outside, Halted]

theorem exit_changed {N source i : ℕ} {key : ℝ} {s : MachineState}
    (h : Config N source key s) (pc : s.pc = 0) (cursor : s.indices 180000 = i)
    (inside : i < N) (different : s.memory (source + 3*i) ≠ key) :
    execute scan 5 s = some (peeked s) ∧ Halted scan (peeked s) := by
  have different' : s.memory (source + i*3) ≠ key := by simpa only [Nat.mul_comm] using different
  simp [execute, step, scan, peeked, pc, h.count, h.source, h.three, h.key, cursor,
    inside, different', Halted]

theorem peeked_config {N source : ℕ} {key : ℝ} {s : MachineState} (h : Config N source key s) :
    Config N source key (peeked s) := by
  rcases h with ⟨count,src,one,three,key⟩
  constructor <;> simp [peeked, count, src, one, three, key]

theorem advance_index_frame (s : MachineState) (k : ℕ) (cursor : k ≠ 180000) (scratch : k ≠ 180005) :
    (advance s).indices k = s.indices k := by simp [advance, Function.update_of_ne cursor, Function.update_of_ne scratch]

theorem advance_real_frame (s : MachineState) (k : ℕ) (scratch : k ≠ 180001) :
    (advance s).registers k = s.registers k := by simp [advance, Function.update_of_ne scratch]

end NLARootBatch.PrecisionRunEnd
end
