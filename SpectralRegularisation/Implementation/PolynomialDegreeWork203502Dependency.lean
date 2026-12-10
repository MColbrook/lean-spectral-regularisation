module

public import SpectralRegularisation

@[expose] public section

/-! Exact degree/leading-coefficient discovery from ordinary complex words.
The fixed program scans padded coefficients with squared-modulus comparisons;
no true degree, nonzero leading word or zero-polynomial flag is an input. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLAPolynomialDegree

open DeterministicSpectralRegularisation Polynomial

def readComplex (memory : ℕ → ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base + 2 * i), memory (base + 2 * i + 1)⟩

def squaredModulus (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

theorem squaredModulus_nonneg (z : ℂ) : 0 ≤ squaredModulus z := by
  unfold squaredModulus
  nlinarith only [mul_self_nonneg z.re, mul_self_nonneg z.im]

theorem squaredModulus_eq_zero_iff (z : ℂ) : squaredModulus z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hr : z.re = 0 := by
      unfold squaredModulus at h
      nlinarith only [h, mul_self_nonneg z.re, mul_self_nonneg z.im]
    have hi : z.im = 0 := by
      unfold squaredModulus at h
      nlinarith only [h, mul_self_nonneg z.re, mul_self_nonneg z.im]
    exact Complex.ext hr hi
  · rintro rfl
    simp [squaredModulus]

theorem squaredModulus_pos_iff (z : ℂ) : 0 < squaredModulus z ↔ z ≠ 0 := by
  constructor
  · intro h hz
    simpa [hz, squaredModulus] using h
  · intro h
    by_contra hn
    exact h ((squaredModulus_eq_zero_iff z).1
      (le_antisymm (le_of_not_gt hn) (squaredModulus_nonneg z)))

theorem coefficient_tail_step (p : Polynomial ℂ) (k : ℕ) (hk : 0 < k)
    (hTail : ∀ i, k ≤ i → p.coeff i = 0) (hTop : p.coeff (k - 1) = 0) :
    ∀ i, k - 1 ≤ i → p.coeff i = 0 := by
  intro i hi
  by_cases h : i = k - 1
  · simpa [h] using hTop
  · exact hTail i (by omega)

theorem degree_of_top_coefficient (p : Polynomial ℂ) (k : ℕ) (hk : 0 < k)
    (hTail : ∀ i, k ≤ i → p.coeff i = 0) (hTop : p.coeff (k - 1) ≠ 0) :
    p ≠ 0 ∧ p.natDegree = k - 1 ∧ p.leadingCoeff = p.coeff (k - 1) := by
  have hp : p ≠ 0 := by intro hp; simp [hp] at hTop
  have hDegree : p.degree < (k : WithBot ℕ) := (degree_lt_iff_coeff_zero p k).2 hTail
  have hNat : p.natDegree < k := by
    rw [degree_eq_natDegree hp] at hDegree
    exact_mod_cast hDegree
  have hLower : k - 1 ≤ p.natDegree := le_natDegree_of_ne_zero hTop
  have hExact : p.natDegree = k - 1 := by omega
  exact ⟨hp, hExact, by simpa [hExact] using p.coeff_natDegree.symm⟩

def degreeProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 2 2,
  .indexLiteral 4 0 3,
  .indexAdd 1 0 4 4,
  .literal 7 0 5,
  .literal 8 0 6,
  .literal 9 0 7,
  .indexBranchLT 4 1 8 21,
  .indexSub 5 1 2 9,
  .indexMul 5 5 3 10,
  .indexAdd 5 15 5 11,
  .read 8 5 12,
  .indexAdd 5 5 2 13,
  .read 9 5 14,
  .mul 0 8 8 15,
  .mul 1 9 9 16,
  .add 0 0 1 17,
  .branchLT 7 0 19 18,
  .indexSub 1 1 2 7,
  .indexAdd 16 1 4 20,
  .indexSub 1 1 2 23,
  .indexLiteral 16 0 22,
  .indexLiteral 1 0 23,
  .halt]

theorem degreeProgram_length : degreeProgram.length = 24 := by decide

theorem degreeProgram_keeps_count : programKeepsIndex degreeProgram 0 := by
  unfold programKeepsIndex
  decide

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      2 1) 3 2) 4 0) 1 (s.indices 0)
    registers := Function.update (Function.update (Function.update s.registers 7 0) 8 0) 9 0}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute degreeProgram 7 s = some (readyState s) := by
  simp [execute, step, degreeProgram, hpc, readyState]

def addressState (s : MachineState) : MachineState :=
  {s with pc := 11, indices := Function.update s.indices 5 (s.indices 15 + 2 * (s.indices 1 - 1))}

theorem address_execute (s : MachineState) (hpc : s.pc = 8)
    (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2) :
    execute degreeProgram 3 s = some (addressState s) := by
  simp [execute, step, degreeProgram, hpc, hOne, hTwo, addressState, Function.update_idem, Nat.mul_comm]

def loadedState (s : MachineState) (c : ℂ) : MachineState :=
  {s with
    pc := 14
    indices := Function.update s.indices 5 (s.indices 5 + 1)
    registers := Function.update (Function.update s.registers 8 c.re) 9 c.im}

theorem load_execute (s : MachineState) (c : ℂ) (hpc : s.pc = 11)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 5) = c.re)
    (hIm : s.memory (s.indices 5 + 1) = c.im) :
    execute degreeProgram 3 s = some (loadedState s c) := by
  simp [execute, step, degreeProgram, hpc, hOne, hRe, hIm, loadedState]

def testedState (s : MachineState) : MachineState :=
  {s with
    pc := 17
    registers := Function.update (Function.update (Function.update s.registers
      0 (s.registers 8 * s.registers 8)) 1 (s.registers 9 * s.registers 9))
      0 (s.registers 8 * s.registers 8 + s.registers 9 * s.registers 9)}

theorem test_execute (s : MachineState) (hpc : s.pc = 14) :
    execute degreeProgram 3 s = some (testedState s) := by
  simp [execute, step, degreeProgram, hpc, testedState]

def probedState (s : MachineState) (c : ℂ) : MachineState :=
  testedState (loadedState (addressState s) c)

theorem probe_execute (s : MachineState) (c : ℂ) (hpc : s.pc = 8)
    (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2)
    (hRe : s.memory (s.indices 15 + 2 * (s.indices 1 - 1)) = c.re)
    (hIm : s.memory (s.indices 15 + 2 * (s.indices 1 - 1) + 1) = c.im) :
    execute degreeProgram 9 s = some (probedState s c) := by
  have ha := address_execute s hpc hOne hTwo
  have hl := load_execute (addressState s) c rfl (by simpa [addressState] using hOne)
    (by simpa [addressState] using hRe) (by simpa [addressState] using hIm)
  have ht := test_execute (loadedState (addressState s) c) rfl
  exact NLAScalarTrialSelector.execute_trans _ 6 3 s (loadedState (addressState s) c) _
    (NLAScalarTrialSelector.execute_trans _ 3 3 s (addressState s) _ ha hl) ht

theorem probedState_pc_update (s : MachineState) (c : ℂ) (pc : ℕ) :
    probedState {s with pc := pc} c = probedState s c := rfl

theorem probedState_index (s : MachineState) (c : ℂ) (i : ℕ) (hi : i ≠ 5) :
    (probedState s c).indices i = s.indices i := by
  simp [probedState, testedState, loadedState, addressState, Function.update_of_ne hi]

theorem probedState_high_registers (s : MachineState) (c : ℂ) (i : ℕ) (hi : 10 ≤ i) :
    (probedState s c).registers i = s.registers i := by
  simp [probedState, testedState, loadedState, addressState,
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 8), Function.update_of_ne (by omega : i ≠ 9)]

theorem probedState_test (s : MachineState) (c : ℂ) :
    (probedState s c).registers 0 = squaredModulus c ∧
      (probedState s c).registers 7 = s.registers 7 ∧
      (probedState s c).registers 8 = c.re ∧ (probedState s c).registers 9 = c.im := by
  simp [probedState, testedState, loadedState, addressState, squaredModulus]

def discardedState (s : MachineState) : MachineState :=
  {s with pc := 7, indices := Function.update s.indices 1 (s.indices 1 - 1)}

theorem discard_execute (s : MachineState) (hpc : s.pc = 17)
    (hOne : s.indices 2 = 1) (hZero7 : s.registers 7 = 0) (hZero0 : s.registers 0 = 0) :
    execute degreeProgram 2 s = some (discardedState s) := by
  simp [execute, step, degreeProgram, hpc, hOne, hZero7, hZero0, discardedState]

def foundState (s : MachineState) : MachineState :=
  {s with
    pc := 23
    indices := Function.update (Function.update s.indices 16 (s.indices 1))
      1 (s.indices 1 - 1)}

theorem found_execute (s : MachineState) (hpc : s.pc = 17)
    (hOne : s.indices 2 = 1) (hZeroIndex : s.indices 4 = 0)
    (hZero7 : s.registers 7 = 0) (hPositive : 0 < s.registers 0) :
    execute degreeProgram 3 s = some (foundState s) := by
  simp [execute, step, degreeProgram, hpc, hOne, hZeroIndex, hZero7, hPositive, foundState]

def zeroState (s : MachineState) : MachineState :=
  {s with pc := 23, indices := Function.update (Function.update s.indices 16 0) 1 0}

theorem zero_execute (s : MachineState) (hpc : s.pc = 7)
    (hCounter : s.indices 1 = 0) (hZeroIndex : s.indices 4 = 0) :
    execute degreeProgram 3 s = some (zeroState s) := by
  simp [execute, step, degreeProgram, hpc, hCounter, hZeroIndex, zeroState]

structure HeaderInvariant (p : Polynomial ℂ) (initial : MachineState) (k : ℕ)
    (s : MachineState) : Prop where
  counter : s.indices 1 = k
  one : s.indices 2 = 1
  two : s.indices 3 = 2
  zeroIndex : s.indices 4 = 0
  zeroReal : s.registers 7 = 0
  leadRe : s.registers 8 = 0
  leadIm : s.registers 9 = 0
  memory : s.memory = initial.memory
  indices : ∀ i, 6 ≤ i → i ≠ 16 → s.indices i = initial.indices i
  registers : ∀ i, 10 ≤ i → s.registers i = initial.registers i
  tail : ∀ i, k ≤ i → p.coeff i = 0

theorem readyState_invariant (N : ℕ) (p : Polynomial ℂ) (s : MachineState)
    (hN : s.indices 0 = N) (hp : p.degree < (N : WithBot ℕ)) :
    HeaderInvariant p s N (readyState s) := by
  constructor
  · simpa [readyState] using hN
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · rfl
  · intro i hi _
    simp [readyState, Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4)]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 7),
      Function.update_of_ne (by omega : i ≠ 8), Function.update_of_ne (by omega : i ≠ 9)]
  · exact (degree_lt_iff_coeff_zero p N).1 hp

theorem discardedState_invariant {p : Polynomial ℂ} {initial s : MachineState} {k : ℕ}
    (h : HeaderInvariant p initial (k + 1) s) (hTop : p.coeff k = 0) :
    HeaderInvariant p initial k (discardedState (probedState s 0)) := by
  constructor
  · simp [discardedState, probedState_index s 0 1 (by decide), h.counter]
  · simpa [discardedState] using (probedState_index s 0 2 (by decide)).trans h.one
  · simpa [discardedState] using (probedState_index s 0 3 (by decide)).trans h.two
  · simpa [discardedState] using (probedState_index s 0 4 (by decide)).trans h.zeroIndex
  · exact (probedState_test s 0).2.1.trans h.zeroReal
  · simpa [discardedState] using (probedState_test s 0).2.2.1
  · simpa [discardedState] using (probedState_test s 0).2.2.2
  · exact h.memory
  · intro i hi hi16
    simpa [discardedState, Function.update_of_ne (by omega : i ≠ 1)] using
      (probedState_index s 0 i (by omega)).trans (h.indices i hi hi16)
  · intro i hi
    exact (probedState_high_registers s 0 i hi).trans (h.registers i hi)
  · simpa using coefficient_tail_step p (k + 1) (by omega) h.tail (by simpa using hTop)

structure DegreeOutput (p : Polynomial ℂ) (initial final : MachineState) : Prop where
  degree : final.indices 1 = p.natDegree
  count : final.indices 16 = if p = 0 then 0 else p.natDegree + 1
  leadRe : final.registers 8 = p.leadingCoeff.re
  leadIm : final.registers 9 = p.leadingCoeff.im
  memory : final.memory = initial.memory
  indices : ∀ i, 6 ≤ i → i ≠ 16 → final.indices i = initial.indices i
  registers : ∀ i, 10 ≤ i → final.registers i = initial.registers i

/-- Every omitted leading coefficient is actually read and tested. The count
zero flag disambiguates a zero polynomial from a nonzero constant. -/
theorem scan_loop (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hBase : initial.indices 15 = base)
    (hWords : ∀ i < N, readComplex initial.memory base i = p.coeff i)
    (k : ℕ) (s : MachineState) (hk : k ≤ N) (hpc : s.pc = 7)
    (h : HeaderInvariant p initial k s) :
    ∃ t u, execute degreeProgram t s = some u ∧ u.pc = 23 ∧
      DegreeOutput p initial u ∧ u.indices 16 ≤ k ∧ t ≤ 12 * k + 3 := by
  induction k generalizing s with
  | zero =>
    have hp : p = 0 := by ext i; exact h.tail i (Nat.zero_le i)
    have hRun := zero_execute s hpc h.counter h.zeroIndex
    refine ⟨3, zeroState s, hRun, rfl, ?_, by simp [zeroState], by omega⟩
    constructor
    · simp [zeroState, hp]
    · simp [zeroState, hp]
    · simpa [zeroState, hp] using h.leadRe
    · simpa [zeroState, hp] using h.leadIm
    · exact h.memory
    · intro i hi hi16
      simpa [zeroState, Function.update_of_ne hi16, Function.update_of_ne (by omega : i ≠ 1)] using
        h.indices i hi hi16
    · exact h.registers
  | succ k ih =>
    let c := p.coeff k
    have hBaseCurrent : s.indices 15 = base := (h.indices 15 (by decide) (by decide)).trans hBase
    have hWord : readComplex s.memory (s.indices 15) (s.indices 1 - 1) = c := by
      simpa [h.memory, hBaseCurrent, h.counter, c] using hWords k (by omega)
    have hGuard : execute degreeProgram 1 s = some {s with pc := 8} := by
      simp [execute, step, degreeProgram, hpc, h.zeroIndex, h.counter]
    have hProbe : execute degreeProgram 9 {s with pc := 8} = some (probedState s c) := by
      simpa only [probedState_pc_update] using probe_execute {s with pc := 8} c rfl h.one h.two
        (congrArg Complex.re hWord) (congrArg Complex.im hWord)
    have hPrefix : execute degreeProgram 10 s = some (probedState s c) :=
      NLAScalarTrialSelector.execute_trans _ 1 9 s {s with pc := 8} _ hGuard hProbe
    by_cases hc : c = 0
    · have hDiscard := discard_execute (probedState s 0) rfl
        ((probedState_index s 0 2 (by decide)).trans h.one)
        ((probedState_test s 0).2.1.trans h.zeroReal) (by simp [(probedState_test s 0).1, squaredModulus])
      have hNext := discardedState_invariant h (by simpa [c] using hc)
      obtain ⟨t, u, hRest, hUpc, hOut, hCount, hCost⟩ :=
        ih (discardedState (probedState s 0)) (by omega) rfl hNext
      have hPrefixZero : execute degreeProgram 12 s = some (discardedState (probedState s 0)) :=
        NLAScalarTrialSelector.execute_trans _ 10 2 s (probedState s 0) _ (by simpa [hc] using hPrefix) hDiscard
      exact ⟨12 + t, u, NLAScalarTrialSelector.execute_trans _ 12 t s _ u hPrefixZero hRest,
        hUpc, hOut, by omega, by omega⟩
    · have hDegree := degree_of_top_coefficient p (k + 1) (by omega) h.tail (by simpa [c] using hc)
      have hFound := found_execute (probedState s c) rfl
        ((probedState_index s c 2 (by decide)).trans h.one)
        ((probedState_index s c 4 (by decide)).trans h.zeroIndex)
        ((probedState_test s c).2.1.trans h.zeroReal)
        (by rw [(probedState_test s c).1]; exact (squaredModulus_pos_iff c).2 hc)
      have hRun := NLAScalarTrialSelector.execute_trans _ 10 3 s (probedState s c) _ hPrefix hFound
      refine ⟨13, foundState (probedState s c), hRun, rfl, ?_, ?_, by omega⟩
      · constructor
        · simp [foundState, probedState_index s c 1 (by decide), h.counter, hDegree.2.1]
        · simp [foundState, probedState_index s c 1 (by decide), h.counter, hDegree.1, hDegree.2.1]
        · simpa [foundState, c, hDegree.2.2] using (probedState_test s c).2.2.1
        · simpa [foundState, c, hDegree.2.2] using (probedState_test s c).2.2.2
        · exact h.memory
        · intro i hi hi16
          simpa [foundState, Function.update_of_ne hi16, Function.update_of_ne (by omega : i ≠ 1)] using
            (probedState_index s c i (by omega)).trans (h.indices i hi hi16)
        · intro i hi
          exact (probedState_high_registers s c i hi).trans (h.registers i hi)
      · simp [foundState, probedState_index s c 1 (by decide), h.counter]

theorem DegreeOutput.zero_iff {p : Polynomial ℂ} {initial final : MachineState}
    (h : DegreeOutput p initial final) : final.indices 16 = 0 ↔ p = 0 := by
  rw [h.count]
  by_cases hp : p = 0 <;> simp [hp]

def leadingValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

theorem DegreeOutput.leadingValue_eq {p : Polynomial ℂ} {initial final : MachineState}
    (h : DegreeOutput p initial final) : leadingValue final = p.leadingCoeff := by
  exact Complex.ext h.leadRe h.leadIm

theorem DegreeOutput.support {p : Polynomial ℂ} {initial final : MachineState}
    (h : DegreeOutput p initial final) : p.degree < (final.indices 16 : WithBot ℕ) := by
  rw [h.count]
  by_cases hp : p = 0
  · simp [hp]
  · rw [if_neg hp, degree_eq_natDegree hp]
    exact_mod_cast Nat.lt_succ_self p.natDegree

theorem DegreeOutput.scalar_guard {p : Polynomial ℂ} {initial final : MachineState}
    (h : DegreeOutput p initial final) : final.indices 16 = 0 ∨ leadingValue final ≠ 0 := by
  by_cases hp : p = 0
  · exact Or.inl (h.zero_iff.mpr hp)
  · right
    rw [h.leadingValue_eq]
    exact fun hc => hp (leadingCoeff_eq_zero.mp hc)

/-- Ordinary coefficient input alone computes the actual degree, leading
word and effective count, with a zero-count flag and a linear charged bound. -/
theorem degreeProgram_correct (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hN : initial.indices 0 = N) (hBase : initial.indices 15 = base)
    (hp : p.degree < (N : WithBot ℕ))
    (hWords : ∀ i < N, readComplex initial.memory base i = p.coeff i) :
    ∃ t final, execute degreeProgram t initial = some final ∧ Halted degreeProgram final ∧
      final.pc = 23 ∧ DegreeOutput p initial final ∧ final.indices 16 ≤ N ∧
      final.indices 0 = N ∧ t ≤ 12 * N + 10 := by
  have hSetup := setup_execute initial hpc
  obtain ⟨t, final, hLoop, hPc, hOut, hCount, hCost⟩ :=
    scan_loop N base p initial hBase hWords N (readyState initial) (by omega) rfl
      (readyState_invariant N p initial hN hp)
  have hRun := NLAScalarTrialSelector.execute_trans _ 7 t initial (readyState initial) final hSetup hLoop
  refine ⟨7 + t, final, hRun, ?_, hPc, hOut, hCount,
    (execute_keeps_index _ 0 _ initial final degreeProgram_keeps_count hRun).trans hN, by omega⟩
  simp [Halted, hPc, degreeProgram]

theorem degreeProgram_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 0 = N) (hBase : initial.indices 15 = base)
    (hp : p.degree < (N : WithBot ℕ))
    (hWords : ∀ i < N, readComplex initial.memory base i = p.coeff i) :
    ∃ t final, execute (embedProgram before degreeProgram after stop) t initial = some final ∧
      (embedProgram before degreeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 23 ∧ DegreeOutput p initial final ∧ final.indices 16 ≤ N ∧
      final.indices 0 = N ∧ t ≤ 12 * N + 10 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hOut, hCount, hNout, hCost⟩ :=
    degreeProgram_correct N base p {initial with pc := 0} rfl hN hBase hp hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before degreeProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before degreeProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, ?_, hCount, hNout, hCost⟩
  exact ⟨hOut.degree, hOut.count, hOut.leadRe, hOut.leadIm, hOut.memory, hOut.indices, hOut.registers⟩

end NLAPolynomialDegree

end
