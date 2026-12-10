module

public import SpectralRegularisation.Implementation.NewtonReciprocalWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual descending-read, ascending-write reversal of an ordinary complex
coefficient prefix. Source and destination buffers are explicitly disjoint. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLAPolynomialReverseMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal

def reverseProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 2 2,
  .indexLiteral 4 0 3,
  .indexMul 5 0 3 4,
  .indexAdd 5 15 5 5,
  .indexAdd 6 16 4 6,
  .indexBranchLT 4 0 7 17,
  .indexSub 5 5 3 8,
  .read 0 5 9,
  .indexAdd 5 5 2 10,
  .read 1 5 11,
  .indexSub 5 5 2 12,
  .write 6 0 13,
  .indexAdd 6 6 2 14,
  .write 6 1 15,
  .indexAdd 6 6 2 16,
  .indexAdd 4 4 2 6,
  .halt]

theorem reverseProgram_length : reverseProgram.length = 18 := by decide

def readyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 1
  let ix := Function.update ix 3 2
  let ix := Function.update ix 4 0
  let ix := Function.update ix 5 (s.indices 0 * 2)
  let ix := Function.update ix 5 (s.indices 15 + s.indices 0 * 2)
  {s with pc := 6, indices := Function.update ix 6 (s.indices 16)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute reverseProgram 6 s = some (readyState s) := by
  simp [execute, step, reverseProgram, hpc, readyState, Function.update_idem]

def bodyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 5 (s.indices 5 - 2)
  let ix := Function.update ix 6 (s.indices 6 + 2)
  let ix := Function.update ix 4 (s.indices 4 + 1)
  let re := Function.update s.registers 0 (s.memory (s.indices 5 - 2))
  let re := Function.update re 1 (s.memory (s.indices 5 - 1))
  let mem := Function.update s.memory (s.indices 6) (s.memory (s.indices 5 - 2))
  {s with
    pc := 6
    indices := ix
    registers := re
    memory := Function.update mem (s.indices 6 + 1) (s.memory (s.indices 5 - 1))}

theorem body_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2) (hPointer : 2 ≤ s.indices 5) :
    execute reverseProgram 10 s = some (bodyState s) := by
  have hIm : s.indices 5 - 2 + 1 = s.indices 5 - 1 := by omega
  have hBack : s.indices 5 - 1 - 1 = s.indices 5 - 2 := by omega
  simp [execute, step, reverseProgram, hpc, hOne, hTwo, hIm, hBack, bodyState,
    Nat.add_assoc, Function.update_idem]

theorem bodyState_pc_update (s : MachineState) (pc : ℕ) : bodyState {s with pc := pc} = bodyState s := rfl

theorem bodyState_frames (s : MachineState) :
    (bodyState s).pc = 6 ∧ (bodyState s).indices 5 = s.indices 5 - 2 ∧
      (bodyState s).indices 6 = s.indices 6 + 2 ∧ (bodyState s).indices 4 = s.indices 4 + 1 ∧
      (∀ i, i ≠ 4 → i ≠ 5 → i ≠ 6 → (bodyState s).indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → (bodyState s).registers i = s.registers i) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bodyState]
  · simp [bodyState]
  · simp [bodyState]
  · intro i hi4 hi5 hi6
    simp [bodyState, Function.update_of_ne hi4, Function.update_of_ne hi5, Function.update_of_ne hi6]
  · intro i hi
    simp [bodyState, Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1)]

def reverseWord (N : ℕ) (p : Polynomial ℂ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (p.coeff (N - 1 - i / 2)).re else (p.coeff (N - 1 - i / 2)).im

theorem reverseWord_even (N : ℕ) (p : Polynomial ℂ) (i : ℕ) :
    reverseWord N p (2 * i) = (p.coeff (N - 1 - i)).re := by simp [reverseWord, Nat.mul_comm]

theorem reverseWord_odd (N : ℕ) (p : Polynomial ℂ) (i : ℕ) :
    reverseWord N p (2 * i + 1) = (p.coeff (N - 1 - i)).im := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [reverseWord, hd, hm]

theorem memory_pair (memory : ℕ → ℝ) (base j : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory base (2 * (j + 1)) values =
      Function.update (Function.update (memoryBlockWrite memory base (2 * j) values)
        (base + 2 * j) (values (2 * j))) (base + 2 * j + 1) (values (2 * j + 1)) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
    memoryBlockWrite_succ, memoryBlockWrite_succ]
  simp only [Nat.add_assoc]

theorem outside_destination (N fb gb addr : ℕ)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hLo : fb ≤ addr) (hHi : addr < fb + 2 * N) : addr < gb ∨ gb + 2 * N ≤ addr := by
  by_contra h
  exact Set.disjoint_left.mp hDisjoint ⟨hLo, hHi⟩ ⟨by omega, by omega⟩

structure LoopInvariant (N fb gb : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = N
  counter : s.indices 4 = j
  source : s.indices 5 = fb + 2 * (N - j)
  destination : s.indices 6 = gb + 2 * j
  one : s.indices 2 = 1
  two : s.indices 3 = 2
  memory : s.memory = memoryBlockWrite initial.memory gb (2 * j) (reverseWord N p)
  indices : ∀ i, 7 ≤ i → s.indices i = initial.indices i
  registers : ∀ i, 2 ≤ i → s.registers i = initial.registers i

theorem LoopInvariant.pc_update {N fb gb j : ℕ} {p : Polynomial ℂ} {initial s : MachineState}
    (h : LoopInvariant N fb gb p initial j s) (pc : ℕ) :
    LoopInvariant N fb gb p initial j {s with pc := pc} :=
  ⟨h.count, h.counter, h.source, h.destination, h.one, h.two, h.memory, h.indices, h.registers⟩

theorem readyState_invariant (N fb gb : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hCount : initial.indices 0 = N) (hF : initial.indices 15 = fb) (hG : initial.indices 16 = gb) :
    LoopInvariant N fb gb p initial 0 (readyState initial) := by
  constructor
  · simpa [readyState] using hCount
  · simp [readyState]
  · simp [readyState, hCount, hF, Nat.mul_comm]
  · simp [readyState, hG]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState, memoryBlockWrite_zero]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4), Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6)]
  · intros; rfl

theorem LoopInvariant.source_words {N fb gb j : ℕ} {p : Polynomial ℂ} {initial s : MachineState}
    (h : LoopInvariant N fb gb p initial j s) (hj : j ≤ N)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hWords : ∀ i < N, readComplex initial.memory fb i = p.coeff i) :
    ∀ i < N, readComplex s.memory fb i = p.coeff i := by
  intro i hi
  apply Eq.trans _ (hWords i hi)
  apply Complex.ext
  · change s.memory (fb + 2 * i) = initial.memory (fb + 2 * i)
    rw [h.memory]
    apply memoryBlockWrite_outside
    have hOut := outside_destination N fb gb (fb + 2 * i) hDisjoint (by omega) (by omega)
    rcases hOut with h | h <;> omega
  · change s.memory (fb + 2 * i + 1) = initial.memory (fb + 2 * i + 1)
    rw [h.memory]
    apply memoryBlockWrite_outside
    have hOut := outside_destination N fb gb (fb + 2 * i + 1) hDisjoint (by omega) (by omega)
    rcases hOut with h | h <;> omega

theorem invariant_next {N fb gb j : ℕ} {p : Polynomial ℂ} {initial s : MachineState}
    (h : LoopInvariant N fb gb p initial j s) (hj : j < N)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hWords : ∀ i < N, readComplex initial.memory fb i = p.coeff i) :
    LoopInvariant N fb gb p initial (j + 1) (bodyState s) := by
  have hRead := h.source_words (by omega) hDisjoint hWords (N - 1 - j) (by omega)
  have hRe : s.memory (s.indices 5 - 2) = (p.coeff (N - 1 - j)).re := by
    have hAddr : s.indices 5 - 2 = fb + 2 * (N - 1 - j) := by rw [h.source]; omega
    simpa [readComplex, hAddr] using congrArg Complex.re hRead
  have hIm : s.memory (s.indices 5 - 1) = (p.coeff (N - 1 - j)).im := by
    have hAddr : s.indices 5 - 1 = fb + 2 * (N - 1 - j) + 1 := by rw [h.source]; omega
    simpa [readComplex, hAddr] using congrArg Complex.im hRead
  obtain ⟨_hPc, hSource, hDestination, hCounter, hI, hR⟩ := bodyState_frames s
  constructor
  · exact (hI 0 (by decide) (by decide) (by decide)).trans h.count
  · rw [hCounter, h.counter]
  · rw [hSource, h.source]
    omega
  · rw [hDestination, h.destination]
    omega
  · exact (hI 2 (by decide) (by decide) (by decide)).trans h.one
  · exact (hI 3 (by decide) (by decide) (by decide)).trans h.two
  · change Function.update (Function.update s.memory (s.indices 6) (s.memory (s.indices 5 - 2)))
      (s.indices 6 + 1) (s.memory (s.indices 5 - 1)) = _
    rw [hRe, hIm, h.memory, h.destination, memory_pair, reverseWord_even, reverseWord_odd]
  · intro i hi
    exact (hI i (by omega) (by omega) (by omega)).trans (h.indices i hi)
  · intro i hi
    exact (hR i hi).trans (h.registers i hi)

theorem reverse_loop (N fb gb : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hWords : ∀ i < N, readComplex initial.memory fb i = p.coeff i)
    (remaining j : ℕ) (s : MachineState) (hSum : j + remaining = N)
    (hpc : s.pc = 6) (h : LoopInvariant N fb gb p initial j s) :
    ∃ final, execute reverseProgram (11 * remaining + 1) s = some final ∧
      final.pc = 17 ∧ LoopInvariant N fb gb p initial N final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = N := by omega
    refine ⟨{s with pc := 17}, ?_, rfl, ?_⟩
    · simp [execute, step, reverseProgram, hpc, h.counter, h.count, hj]
    · simpa only [hj] using h.pc_update 17
  | succ remaining ih =>
    have hj : j < N := by omega
    have hGuard : execute reverseProgram 1 s = some {s with pc := 7} := by
      simp [execute, step, reverseProgram, hpc, h.counter, h.count, hj]
    have hPointer : 2 ≤ s.indices 5 := by rw [h.source]; omega
    have hBody : execute reverseProgram 10 {s with pc := 7} = some (bodyState s) := by
      simpa only [bodyState_pc_update] using body_execute {s with pc := 7} rfl h.one h.two hPointer
    have hPrefix := NLAScalarTrialSelector.execute_trans _ 1 10 s {s with pc := 7} _ hGuard hBody
    obtain ⟨final, hRun, hPc, hInv⟩ := ih (j + 1) (bodyState s) (by omega) rfl
      (invariant_next h hj hDisjoint hWords)
    refine ⟨final, ?_, hPc, hInv⟩
    have hClock : 11 * (remaining + 1) + 1 = 11 + (11 * remaining + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 11 (11 * remaining + 1) s _ final hPrefix hRun

theorem read_reverse_memory (memory : ℕ → ℝ) (N gb i : ℕ) (p : Polynomial ℂ) (hi : i < N) :
    readComplex (memoryBlockWrite memory gb (2 * N) (reverseWord N p)) gb i =
      (truncate N (reflect (N - 1) p)).coeff i := by
  rw [truncate_coeff_below N _ i hi, coeff_reflect, revAt_le (by omega : i ≤ N - 1)]
  apply Complex.ext
  · change memoryBlockWrite memory gb (2 * N) _ (gb + 2 * i) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), reverseWord_even]
  · change memoryBlockWrite memory gb (2 * N) _ (gb + (2 * i + 1)) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), reverseWord_odd]

structure ReverseOutput (N fb gb : ℕ) (p : Polynomial ℂ) (initial final : MachineState) : Prop where
  count : final.indices 0 = N
  counter : final.indices 4 = N
  source : final.indices 5 = fb
  destination : final.indices 6 = gb + 2 * N
  coefficients : ∀ i < N, readComplex final.memory gb i = (truncate N (reflect (N - 1) p)).coeff i
  support : (truncate N (reflect (N - 1) p)).degree < (N : WithBot ℕ)
  memory : ∀ addr, addr < gb ∨ gb + 2 * N ≤ addr → final.memory addr = initial.memory addr
  sourceMemory : ∀ addr, fb ≤ addr → addr < fb + 2 * N → final.memory addr = initial.memory addr
  indices : ∀ i, 7 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 2 ≤ i → final.registers i = initial.registers i

/-- Every ordinary source read and destination write is charged, including
the descending-pointer arithmetic. Empty prefixes cost seven transitions. -/
theorem reverseProgram_correct (N fb gb : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hpc : initial.pc = 0) (hCount : initial.indices 0 = N)
    (hF : initial.indices 15 = fb) (hG : initial.indices 16 = gb)
    (hWords : ∀ i < N, readComplex initial.memory fb i = p.coeff i) :
    ∃ final, execute reverseProgram (11 * N + 7) initial = some final ∧ Halted reverseProgram final ∧
      final.pc = 17 ∧ ReverseOutput N fb gb p initial final := by
  have hSetup := setup_execute initial hpc
  obtain ⟨final, hLoop, hPc, hInv⟩ := reverse_loop N fb gb p initial hDisjoint hWords N 0
    (readyState initial) (by omega) rfl (readyState_invariant N fb gb p initial hCount hF hG)
  have hRun : execute reverseProgram (11 * N + 7) initial = some final := by
    have hClock : 11 * N + 7 = 6 + (11 * N + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 6 (11 * N + 1) initial _ final hSetup hLoop
  have hMemory : ∀ addr, addr < gb ∨ gb + 2 * N ≤ addr → final.memory addr = initial.memory addr := by
    intro addr hAddr
    rw [hInv.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ hAddr
  refine ⟨final, hRun, ?_, hPc, ?_⟩
  · simp [Halted, hPc, reverseProgram]
  · constructor
    · exact hInv.count
    · exact hInv.counter
    · simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hInv.source
    · exact hInv.destination
    · intro i hi
      rw [hInv.memory]
      exact read_reverse_memory initial.memory N gb i p hi
    · exact truncate_degree N _
    · exact hMemory
    · intro addr hLo hHi
      exact hMemory addr (outside_destination N fb gb addr hDisjoint hLo hHi)
    · exact hInv.indices
    · exact hInv.registers

theorem reverseProgram_in_caller (before after : Program) (stop : Instruction)
    (N fb gb : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hDisjoint : Disjoint (Set.Ico fb (fb + 2 * N)) (Set.Ico gb (gb + 2 * N)))
    (hpc : initial.pc = before.length) (hCount : initial.indices 0 = N)
    (hF : initial.indices 15 = fb) (hG : initial.indices 16 = gb)
    (hWords : ∀ i < N, readComplex initial.memory fb i = p.coeff i) :
    ∃ final, execute (embedProgram before reverseProgram after stop) (11 * N + 7) initial = some final ∧
      (embedProgram before reverseProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 17 ∧ ReverseOutput N fb gb p initial final := by
  obtain ⟨final, hRun, hHalt, hPc, hOut⟩ :=
    reverseProgram_correct N fb gb p {initial with pc := 0} hDisjoint rfl hCount hF hG hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before reverseProgram after stop (11 * N + 7)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨relocateState before.length final, hAll,
    embedProgram_halt_target before reverseProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, ?_⟩
  exact ⟨hOut.count, hOut.counter, hOut.source, hOut.destination, hOut.coefficients,
    hOut.support, hOut.memory, hOut.sourceMemory, hOut.indices, hOut.registers⟩

end NLAPolynomialReverseMachine

end
