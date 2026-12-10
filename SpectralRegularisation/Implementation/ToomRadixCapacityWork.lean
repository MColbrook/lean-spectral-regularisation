module

/- Actual fixed-radix capacity computation from the raw natural count.
    No supplied padding level, index division, real decoder or root opcode. -/
public import SpectralRegularisation.Implementation.ToomDFSIndexFrameWork

@[expose] public section

noncomputable section
namespace NLAToomRadixCapacity
open DeterministicSpectralRegularisation NLAFixedArityToom

/-- Target count is cached in1004; output64 is k^clog_k(target), output65 its level. -/
def capacityProgram (k : ℕ) : Program := [
  .indexLiteral 64 1 1,
  .indexLiteral 65 0 2,
  .indexLiteral 66 k 3,
  .indexLiteral 67 1 4,
  .indexBranchLT 64 1004 5 7,
  .indexMul 64 64 66 6,
  .indexAdd 65 65 67 4,
  .halt]

theorem capacityProgram_length (k : ℕ) : (capacityProgram k).length = 8 := rfl

def stage (k level : ℕ) (s : MachineState) : MachineState :=
  {s with pc := 4,indices := Function.update (Function.update (Function.update
    (Function.update s.indices 64 (k^level)) 65 level) 66 k) 67 1}

def resultState (k count : ℕ) (s : MachineState) : MachineState :=
  {stage k (Nat.clog k count) s with pc := 7}

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (capacityProgram k) 4 s = some (stage k 0 s) := by
  simp [execute,step,capacityProgram,stage,hpc]

theorem round_execute (k count level : ℕ) (s : MachineState)
    (hTarget : s.indices 1004 = count) (hBefore : k^level < count) :
    execute (capacityProgram k) 3 (stage k level s) = some (stage k (level+1) s) := by
  simp [execute,step,capacityProgram,stage,hTarget,hBefore,pow_succ]
  all_goals
    funext r
    by_cases h64 : r = 64 <;> by_cases h65 : r = 65 <;>
      by_cases h66 : r = 66 <;> by_cases h67 : r = 67 <;> simp_all

theorem loop_from_stage (k count remaining level : ℕ) (hk : 2 ≤ k)
    (hCount : level+remaining = Nat.clog k count) (s : MachineState)
    (hTarget : s.indices 1004 = count) :
    execute (capacityProgram k) (3*remaining+1) (stage k level s) = some (resultState k count s) := by
  induction remaining generalizing level with
  | zero =>
    have hLevel : level = Nat.clog k count := by omega
    subst level
    have hEnd : ¬k^(Nat.clog k count) < count := Nat.not_lt.mpr (Nat.le_pow_clog hk count)
    simp [execute,step,capacityProgram,stage,resultState,hTarget,hEnd]
  | succ remaining ih =>
    have hBefore : k^level < count := Nat.pow_lt_of_lt_clog (by omega)
    rw [show 3*(remaining+1)+1 = 3+(3*remaining+1) by omega,execute_add,
      round_execute k count level s hTarget hBefore,Option.bind_some]
    exact ih (level+1) (by omega)

theorem level_le_size (k level : ℕ) (hk : 2 ≤ k) : level ≤ k^level := by
  induction level with
  | zero => simp
  | succ level ih =>
    have hPositive : 1 ≤ k^level := by
      have h := pow_pos (by omega : 0 < k) level
      omega
    calc
      level+1 ≤ k^level+1 := Nat.add_le_add_right ih 1
      _ ≤ 2*k^level := by omega
      _ ≤ k*k^level := Nat.mul_le_mul_right (k^level) hk
      _ = k^(level+1) := by rw [pow_succ];ring

theorem capacityProgram_correct (k count : ℕ) (hk : 2 ≤ k) (s : MachineState)
    (hpc : s.pc = 0) (hTarget : s.indices 1004 = count) :
    ∃ final, execute (capacityProgram k) (3*Nat.clog k count+5) s = some final ∧
      Halted (capacityProgram k) final ∧ final.pc = 7 ∧
      final.indices 64 = paddedCount k count ∧ final.indices 65 = Nat.clog k count ∧
      count ≤ final.indices 64 ∧ final.indices 64 < k*max 1 count ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ∉ [64,65,66,67] → final.indices r = s.indices r) ∧
      3*Nat.clog k count+5 ≤ 3*final.indices 64+5 := by
  have hLoop := loop_from_stage k count (Nat.clog k count) 0 hk (by simp) s hTarget
  have hTrace : execute (capacityProgram k) (3*Nat.clog k count+5) s = some (resultState k count s) := by
    rw [show 3*Nat.clog k count+5 = 4+(3*Nat.clog k count+1) by omega,execute_add,
      setup_execute k s hpc,Option.bind_some]
    exact hLoop
  refine ⟨resultState k count s,hTrace,rfl,rfl,?_,?_,?_,?_,rfl,rfl,?_,?_⟩
  · simp [resultState,stage,paddedCount,paddingLevel]
  · simp [resultState,stage]
  · simpa [resultState,stage,paddedCount,paddingLevel] using count_le_paddedCount k count hk
  · simpa [resultState,stage,paddedCount,paddingLevel] using paddedCount_lt_radix_mul k count hk
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp_all [resultState,stage]
  · have hLevel := level_le_size k (Nat.clog k count) hk
    have hOutput : (resultState k count s).indices 64 = k^(Nat.clog k count) := by
      simp [resultState,stage]
    rw [hOutput]
    omega

theorem capacityProgram_in_caller (before after : Program) (stop : Instruction)
    (k count : ℕ) (hk : 2 ≤ k) (s : MachineState) (hpc : s.pc = before.length)
    (hTarget : s.indices 1004 = count) :
    ∃ final, execute (embedProgram before (capacityProgram k) after stop)
        (3*Nat.clog k count+5) s = some final ∧
      (embedProgram before (capacityProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+7 ∧ final.indices 64 = paddedCount k count ∧
      final.indices 65 = Nat.clog k count ∧ count ≤ final.indices 64 ∧
      final.indices 64 < k*max 1 count ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, r ∉ [64,65,66,67] → final.indices r = s.indices r) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨final,he,hh,hp,h64,h65,hLower,hUpper,hm,hr,hi,ht⟩ :=
    capacityProgram_correct k count hk source rfl hTarget
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hRun := embedProgram_execute before (capacityProgram k) after stop
    (3*Nat.clog k count+5) source final he
  rw [hStart] at hRun
  exact ⟨relocateState before.length final,hRun,
    embedProgram_halt_target before (capacityProgram k) after stop final hh,
    congrArg (before.length+·) hp,h64,h65,hLower,hUpper,hm,hr,hi⟩

end NLAToomRadixCapacity
