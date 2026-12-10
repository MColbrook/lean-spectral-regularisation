module

/- Materialize a finite fixed list of rational literals into ordinary memory.
The trace induction follows the separately reviewed NaturalStackFrames push
pattern, replacing metadata conversion with ordinary rational literals. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLARationalConstantTable

open DeterministicSpectralRegularisation

def constantCode : List ℚ → ℕ → Program
  | [], _ => []
  | q :: rest, start =>
    [.literal 0 q (start + 1), .write 5 0 (start + 2), .indexAdd 5 5 6 (start + 3)] ++
      constantCode rest (start + 3)

def constantOne (s : MachineState) (q : ℚ) : MachineState :=
  {s with
    pc := s.pc + 3
    registers := Function.update s.registers 0 (q : ℝ)
    indices := Function.update s.indices 5 (s.indices 5 + 1)
    memory := Function.update s.memory (s.indices 5) (q : ℝ)}

def constantRun : List ℚ → MachineState → MachineState
  | [], s => s
  | q :: rest, s => constantRun rest (constantOne s q)

theorem constantCode_length (values : List ℚ) (start : ℕ) :
    (constantCode values start).length = 3 * values.length := by
  induction values generalizing start with
  | nil => simp [constantCode]
  | cons q rest ih => simp [constantCode, ih]; omega

theorem constantOne_execute (p : Program) (s : MachineState) (q : ℚ)
    (hOne : s.indices 6 = 1)
    (h0 : p[s.pc]? = some (.literal 0 q (s.pc + 1)))
    (h1 : p[s.pc + 1]? = some (.write 5 0 (s.pc + 2)))
    (h2 : p[s.pc + 2]? = some (.indexAdd 5 5 6 (s.pc + 3))) :
    execute p 3 s = some (constantOne s q) := by
  simp [execute, step, h0, h1, h2, hOne, constantOne]

theorem constantCode_execute (values : List ℚ) (before after : Program) (s : MachineState)
    (hpc : s.pc = before.length) (hOne : s.indices 6 = 1) :
    execute (before ++ constantCode values before.length ++ after) (3 * values.length) s =
      some (constantRun values s) := by
  induction values generalizing before s with
  | nil => simp [constantCode, constantRun, execute]
  | cons q rest ih =>
    let headCode : Program := [.literal 0 q (before.length + 1),
      .write 5 0 (before.length + 2), .indexAdd 5 5 6 (before.length + 3)]
    let p := before ++ constantCode (q :: rest) before.length ++ after
    have h0 : p[s.pc]? = some (.literal 0 q (s.pc + 1)) := by
      rw [hpc]
      simpa [p, constantCode, List.append_assoc] using instruction_at_prefix before
        ([.write 5 0 (before.length + 2), .indexAdd 5 5 6 (before.length + 3)] ++
          constantCode rest (before.length + 3) ++ after) (.literal 0 q (before.length + 1))
    have h1 : p[s.pc + 1]? = some (.write 5 0 (s.pc + 2)) := by
      rw [hpc]
      simpa [p, constantCode, List.append_assoc] using instruction_at_prefix
        (before ++ [.literal 0 q (before.length + 1)])
        ([.indexAdd 5 5 6 (before.length + 3)] ++ constantCode rest (before.length + 3) ++ after)
        (.write 5 0 (before.length + 2))
    have h2 : p[s.pc + 2]? = some (.indexAdd 5 5 6 (s.pc + 3)) := by
      rw [hpc]
      simpa [p, constantCode, List.append_assoc] using instruction_at_prefix
        (before ++ [.literal 0 q (before.length + 1), .write 5 0 (before.length + 2)])
        (constantCode rest (before.length + 3) ++ after) (.indexAdd 5 5 6 (before.length + 3))
    have he := constantOne_execute p s q hOne h0 h1 h2
    let tailBefore := before ++ headCode
    have hp : (constantOne s q).pc = tailBefore.length := by simp [constantOne, tailBefore, headCode, hpc]
    have ho : (constantOne s q).indices 6 = 1 := by simpa [constantOne] using hOne
    have ht := ih tailBefore (constantOne s q) hp ho
    have hProgram : p = tailBefore ++ constantCode rest tailBefore.length ++ after := by
      simp [p, tailBefore, headCode, constantCode, List.append_assoc]
    change execute p (3 * (q :: rest).length) s = _
    rw [show 3 * (q :: rest).length = 3 + 3 * rest.length by simp; omega,
      execute_add, he, Option.bind_some, hProgram]
    exact ht

theorem constantRun_pc (values : List ℚ) (s : MachineState) :
    (constantRun values s).pc = s.pc + 3 * values.length := by
  induction values generalizing s with
  | nil => simp [constantRun]
  | cons q rest ih => simp [constantRun, ih, constantOne]; omega

theorem constantRun_pointer (values : List ℚ) (s : MachineState) :
    (constantRun values s).indices 5 = s.indices 5 + values.length := by
  induction values generalizing s with
  | nil => simp [constantRun]
  | cons q rest ih => simp [constantRun, ih, constantOne]; omega

theorem constantRun_index_frame (values : List ℚ) (s : MachineState) (i : ℕ) (hi : i ≠ 5) :
    (constantRun values s).indices i = s.indices i := by
  induction values generalizing s with
  | nil => rfl
  | cons q rest ih => simpa [constantRun, constantOne, hi] using ih (constantOne s q)

theorem constantRun_real_frame (values : List ℚ) (s : MachineState) (i : ℕ) (hi : i ≠ 0) :
    (constantRun values s).registers i = s.registers i := by
  induction values generalizing s with
  | nil => rfl
  | cons q rest ih => simpa [constantRun, constantOne, hi] using ih (constantOne s q)

def constantMemory : (ℕ → ℝ) → ℕ → List ℚ → (ℕ → ℝ)
  | memory, _, [] => memory
  | memory, base, q :: rest => constantMemory (Function.update memory base (q : ℝ)) (base + 1) rest

theorem constantMemory_outside (memory : ℕ → ℝ) (base : ℕ) (values : List ℚ) (a : ℕ)
    (h : a < base ∨ base + values.length ≤ a) : constantMemory memory base values a = memory a := by
  induction values generalizing memory base with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.length_cons] at h
    have hn : a ≠ base := by omega
    have ht : a < base + 1 ∨ base + 1 + rest.length ≤ a := by omega
    change constantMemory (Function.update memory base (q : ℝ)) (base + 1) rest a = memory a
    rw [ih _ _ ht, Function.update_of_ne hn]

theorem constantMemory_value (memory : ℕ → ℝ) (base : ℕ) (values : List ℚ) (i : ℕ)
    (hi : i < values.length) : constantMemory memory base values (base + i) = (values.getD i 0 : ℝ) := by
  induction values generalizing memory base i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero =>
      change constantMemory (Function.update memory base (q : ℝ)) (base + 1) rest base = (q : ℝ)
      rw [constantMemory_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
    | succ i =>
      change constantMemory (Function.update memory base (q : ℝ)) (base + 1) rest (base + (i + 1)) =
        (rest.getD i 0 : ℝ)
      rw [show base + (i + 1) = (base + 1) + i by omega]
      exact ih _ _ i (by simpa using hi)

theorem constantRun_memory (values : List ℚ) (s : MachineState) :
    (constantRun values s).memory = constantMemory s.memory (s.indices 5) values := by
  induction values generalizing s with
  | nil => rfl
  | cons q rest ih =>
    rw [constantRun, ih]
    rfl

def constantInitial (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 6 1}

def constantProgram (values : List ℚ) : Program :=
  [.indexLiteral 6 1 1] ++ constantCode values 1 ++ [.halt]

theorem constantProgram_length (values : List ℚ) : (constantProgram values).length = 3 * values.length + 2 := by
  simp [constantProgram, constantCode_length]

/-- For a list fixed by an algorithm, this is a fixed finite program, using
only actual rational literal, write and pointer-add instructions. -/
theorem constantProgram_correct (values : List ℚ) (base : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 5 = base) :
    ∃ final, execute (constantProgram values) (3 * values.length + 1) initial = some final ∧
      Halted (constantProgram values) final ∧ final.pc = 3 * values.length + 1 ∧
      final.indices 5 = base + values.length ∧
      (∀ i < values.length, final.memory (base + i) = (values.getD i 0 : ℝ)) ∧
      (∀ a, a < base ∨ base + values.length ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 5 → i ≠ 6 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = initial.registers i) := by
  let final := constantRun values (constantInitial initial)
  have hSetup : execute (constantProgram values) 1 initial = some (constantInitial initial) := by
    simp [execute, step, constantProgram, hpc, constantInitial]
  have hTail : execute (constantProgram values) (3 * values.length) (constantInitial initial) = some final := by
    simpa [constantProgram, final] using constantCode_execute values [.indexLiteral 6 1 1] [.halt]
      (constantInitial initial) rfl (by simp [constantInitial])
  have hp : final.pc = 3 * values.length + 1 := by
    simp [final, constantRun_pc, constantInitial]
    omega
  have hm : final.memory = constantMemory initial.memory base values := by
    change (constantRun values (constantInitial initial)).memory = _
    rw [constantRun_memory]
    simp only [constantInitial, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), hBase]
  refine ⟨final, ?_, ?_, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 3 * values.length + 1 = 1 + 3 * values.length by omega,
      execute_add, hSetup, Option.bind_some]
    exact hTail
  · let before := [.indexLiteral 6 1 1] ++ constantCode values 1
    have hLen : before.length = 3 * values.length + 1 := by simp [before, constantCode_length]
    change (before ++ [.halt])[final.pc]? = some .halt
    rw [hp, ← hLen]
    exact instruction_at_prefix before [] .halt
  · simp [final, constantRun_pointer, constantInitial, hBase]
  · intro i hi
    rw [hm]
    exact constantMemory_value _ _ _ i hi
  · intro a ha
    rw [hm]
    exact constantMemory_outside _ _ _ _ ha
  · intro i hi5 hi6
    change (constantRun values (constantInitial initial)).indices i = _
    rw [constantRun_index_frame _ _ i hi5]
    simp [constantInitial, hi6]
  · intro i hi
    change (constantRun values (constantInitial initial)).registers i = _
    rw [constantRun_real_frame _ _ i hi]
    rfl

theorem constantProgram_in_caller (before after : Program) (stop : Instruction)
    (values : List ℚ) (base : ℕ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hBase : initial.indices 5 = base) :
    ∃ final, execute (embedProgram before (constantProgram values) after stop)
        (3 * values.length + 1) initial = some final ∧
      (embedProgram before (constantProgram values) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + (3 * values.length + 1) ∧
      final.indices 5 = base + values.length ∧
      (∀ i < values.length, final.memory (base + i) = (values.getD i 0 : ℝ)) ∧
      (∀ a, a < base ∨ base + values.length ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 5 → i ≠ 6 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨final, he, hh, hp, hPointer, hWords, hOutside, hi, hr⟩ :=
    constantProgram_correct values base source rfl hBase
  have hStart : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length final, ?_, ?_, ?_, hPointer, hWords, hOutside, hi, hr⟩
  · have h := embedProgram_execute before (constantProgram values) after stop
      (3 * values.length + 1) source final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (constantProgram values) after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLARationalConstantTable
