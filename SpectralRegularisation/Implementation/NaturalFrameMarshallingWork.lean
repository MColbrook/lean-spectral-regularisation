module

public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLANaturalFrameMarshalling

open DeterministicSpectralRegularisation

/-- Fixed register windows, not input-length-dependent code. Register7 is the
charged zero source; persistent and serialization windows must be disjoint. -/
def copyCode : ℕ → ℕ → ℕ → ℕ → Program
  | 0, _, _, _ => []
  | F + 1, src, dst, start =>
    [.indexAdd dst src 7 (start + 1)] ++ copyCode F (src + 1) (dst + 1) (start + 1)

def copyOne (s : MachineState) (src dst : ℕ) : MachineState :=
  {s with pc := s.pc + 1, indices := Function.update s.indices dst (s.indices src)}

def copyRun : ℕ → ℕ → ℕ → MachineState → MachineState
  | 0, _, _, s => s
  | F + 1, src, dst, s => copyRun F (src + 1) (dst + 1) (copyOne s src dst)

theorem copyCode_length (F src dst start : ℕ) : (copyCode F src dst start).length = F := by
  induction F generalizing src dst start with
  | zero => rfl
  | succ F ih => simp [copyCode, ih]

theorem copyRun_pc (F src dst : ℕ) (s : MachineState) :
    (copyRun F src dst s).pc = s.pc + F := by
  induction F generalizing src dst s with
  | zero => simp [copyRun]
  | succ F ih => simp [copyRun, ih, copyOne]; omega

theorem copyRun_index_outside (F src dst : ℕ) (s : MachineState) (i : ℕ)
    (h : i < dst ∨ dst + F ≤ i) : (copyRun F src dst s).indices i = s.indices i := by
  induction F generalizing src dst s with
  | zero => rfl
  | succ F ih =>
    change (copyRun F (src + 1) (dst + 1) (copyOne s src dst)).indices i = _
    rw [ih _ _ _ (by omega)]
    simp [copyOne, Function.update_of_ne (by omega : i ≠ dst)]

theorem copyRun_memory (F src dst : ℕ) (s : MachineState) :
    (copyRun F src dst s).memory = s.memory := by
  induction F generalizing src dst s with
  | zero => rfl
  | succ F ih => exact ih (src + 1) (dst + 1) (copyOne s src dst)

theorem copyRun_reals (F src dst : ℕ) (s : MachineState) :
    (copyRun F src dst s).registers = s.registers := by
  induction F generalizing src dst s with
  | zero => rfl
  | succ F ih => exact ih (src + 1) (dst + 1) (copyOne s src dst)

theorem copyRun_value (F src dst : ℕ) (s : MachineState)
    (hDisjoint : dst + F ≤ src ∨ src + F ≤ dst) (i : ℕ) (hi : i < F) :
    (copyRun F src dst s).indices (dst + i) = s.indices (src + i) := by
  induction F generalizing src dst s i with
  | zero => omega
  | succ F ih =>
    cases i with
    | zero =>
      change (copyRun F (src + 1) (dst + 1) (copyOne s src dst)).indices (dst + 0) = _
      rw [copyRun_index_outside _ _ _ _ _ (Or.inl (by omega))]
      simp [copyOne]
    | succ i =>
      have hRest : (dst + 1) + F ≤ src + 1 ∨ (src + 1) + F ≤ dst + 1 := by omega
      change (copyRun F (src + 1) (dst + 1) (copyOne s src dst)).indices (dst + (i + 1)) = _
      rw [show dst + (i + 1) = (dst + 1) + i by omega, ih _ _ _ hRest i (by omega)]
      change Function.update s.indices dst (s.indices src) (src + 1 + i) = s.indices (src + (i + 1))
      rw [Function.update_of_ne (by omega : src + 1 + i ≠ dst)]
      congr 1
      omega

theorem copyCode_execute (F src dst : ℕ) (before after : Program) (s : MachineState)
    (hDest : 8 ≤ dst) (hpc : s.pc = before.length) (hZero : s.indices 7 = 0) :
    execute (before ++ copyCode F src dst before.length ++ after) F s = some (copyRun F src dst s) := by
  induction F generalizing src dst before s with
  | zero => simp [copyCode, copyRun, execute]
  | succ F ih =>
    let p := before ++ copyCode (F + 1) src dst before.length ++ after
    have hFetch : p[s.pc]? = some (.indexAdd dst src 7 (s.pc + 1)) := by
      rw [hpc]
      simpa [p, copyCode, List.append_assoc] using instruction_at_prefix before
        (copyCode F (src + 1) (dst + 1) (before.length + 1) ++ after)
        (.indexAdd dst src 7 (before.length + 1))
    have he : execute p 1 s = some (copyOne s src dst) := by
      simp [execute, step, hFetch, hZero, copyOne]
    let tailBefore := before ++ [.indexAdd dst src 7 (before.length + 1)]
    have hp : (copyOne s src dst).pc = tailBefore.length := by simp [copyOne, tailBefore, hpc]
    have hz : (copyOne s src dst).indices 7 = 0 := by
      simpa [copyOne, Function.update_of_ne (by omega : (7 : ℕ) ≠ dst)] using hZero
    have hTail := ih (src + 1) (dst + 1) tailBefore (copyOne s src dst) (by omega) hp hz
    have hProgram : p = tailBefore ++ copyCode F (src + 1) (dst + 1) tailBefore.length ++ after := by
      simp [p, copyCode, tailBefore, List.append_assoc]
    change execute p (F + 1) s = _
    rw [show F + 1 = 1 + F by omega, execute_add, he, Option.bind_some, hProgram]
    simpa only [Nat.add_comm 1 F, copyRun] using hTail

def copyInitial (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 7 0}

def metadataCopyProgram (F src dst : ℕ) : Program :=
  [.indexLiteral 7 0 1] ++ copyCode F src dst 1 ++ [.halt]

theorem metadataCopyProgram_length (F src dst : ℕ) : (metadataCopyProgram F src dst).length = F + 2 := by
  simp [metadataCopyProgram, copyCode_length]

/-- Actual fixed-window marshaling, including zero setup. No metadata-size or
value bound is needed for these ordinary Nat-register copies. -/
theorem metadataCopyProgram_correct (F src dst : ℕ) (initial : MachineState)
    (hSrc : 8 ≤ src) (hDst : 8 ≤ dst) (hDisjoint : dst + F ≤ src ∨ src + F ≤ dst)
    (hpc : initial.pc = 0) :
    ∃ final : MachineState,
      execute (metadataCopyProgram F src dst) (F + 1) initial = some final ∧
      Halted (metadataCopyProgram F src dst) final ∧ final.pc = F + 1 ∧
      (∀ i < F, final.indices (dst + i) = initial.indices (src + i)) ∧
      (∀ i, (i < dst ∨ dst + F ≤ i) → i ≠ 7 → final.indices i = initial.indices i) ∧
      final.memory = initial.memory ∧ final.registers = initial.registers := by
  let final := copyRun F src dst (copyInitial initial)
  have hSetup : execute (metadataCopyProgram F src dst) 1 initial = some (copyInitial initial) := by
    simp [execute, step, metadataCopyProgram, hpc, copyInitial]
  have hBody : execute (metadataCopyProgram F src dst) F (copyInitial initial) = some final := by
    simpa [metadataCopyProgram, final] using copyCode_execute F src dst [.indexLiteral 7 0 1]
      [.halt] (copyInitial initial) hDst rfl (by simp [copyInitial])
  have hp : final.pc = F + 1 := by simp [final, copyRun_pc, copyInitial] <;> omega
  refine ⟨final, ?_, ?_, hp, ?_, ?_, copyRun_memory _ _ _ _, copyRun_reals _ _ _ _⟩
  · rw [show F + 1 = 1 + F by omega, execute_add, hSetup, Option.bind_some]
    exact hBody
  · let before := [.indexLiteral 7 0 1] ++ copyCode F src dst 1
    have hLen : before.length = F + 1 := by simp [before, copyCode_length] <;> omega
    change (before ++ [.halt])[final.pc]? = some .halt
    rw [hp, ← hLen]
    exact instruction_at_prefix before [] .halt
  · intro i hi
    change (copyRun F src dst (copyInitial initial)).indices (dst + i) = _
    rw [copyRun_value _ _ _ _ hDisjoint i hi]
    simp [copyInitial, Function.update_of_ne (by omega : src + i ≠ 7)]
  · intro i hOut hNe
    change (copyRun F src dst (copyInitial initial)).indices i = _
    rw [copyRun_index_outside _ _ _ _ i hOut]
    simp [copyInitial, hNe]

theorem metadataCopyProgram_in_caller (before after : Program) (stop : Instruction)
    (F src dst : ℕ) (initial : MachineState)
    (hSrc : 8 ≤ src) (hDst : 8 ≤ dst) (hDisjoint : dst + F ≤ src ∨ src + F ≤ dst)
    (hpc : initial.pc = before.length) :
    ∃ final : MachineState,
      execute (embedProgram before (metadataCopyProgram F src dst) after stop) (F + 1) initial = some final ∧
      (embedProgram before (metadataCopyProgram F src dst) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + (F + 1) ∧
      (∀ i < F, final.indices (dst + i) = initial.indices (src + i)) ∧
      (∀ i, (i < dst ∨ dst + F ≤ i) → i ≠ 7 → final.indices i = initial.indices i) ∧
      final.memory = initial.memory ∧ final.registers = initial.registers := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, hi, hio, hm, hr⟩ :=
    metadataCopyProgram_correct F src dst source hSrc hDst hDisjoint rfl
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, hi, hio, hm, hr⟩
  · have h := embedProgram_execute before (metadataCopyProgram F src dst) after stop (F + 1) source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before (metadataCopyProgram F src dst) after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLANaturalFrameMarshalling
