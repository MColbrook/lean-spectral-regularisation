module

public import SpectralRegularisation.Implementation.NewtonReciprocalWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual linear array correction for Newton reciprocal steps. It replaces
the stored prefix of p by the stored prefix of 2-p, without a product oracle,
division, or an uncharged coefficient update. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLANewtonCorrectionMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial NLANewtonReciprocal

def correctionProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 0 2,
  .indexLiteral 6 0 3,
  .indexAdd 5 15 3 4,
  .literal 7 0 5,
  .literal 8 2 6,
  .indexBranchLT 6 0 7 16,
  .read 0 5 8,
  .sub 0 7 0 9,
  .write 5 0 10,
  .indexAdd 5 5 2 11,
  .read 1 5 12,
  .sub 1 7 1 13,
  .write 5 1 14,
  .indexAdd 5 5 2 15,
  .indexAdd 6 6 2 6,
  .indexBranchLT 3 0 17 20,
  .read 0 15 18,
  .add 0 0 8 19,
  .write 15 0 20,
  .halt]

theorem correctionProgram_length : correctionProgram.length = 21 := by decide

theorem correctionProgram_keeps_count : programKeepsIndex correctionProgram 0 := by
  unfold programKeepsIndex
  decide

def readyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 1
  let ix := Function.update ix 3 0
  let ix := Function.update ix 6 0
  let ix := Function.update ix 5 (s.indices 15)
  let re := Function.update s.registers 7 0
  {s with pc := 6, indices := ix, registers := Function.update re 8 2}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute correctionProgram 6 s = some (readyState s) := by
  simp [execute, step, correctionProgram, hpc, readyState]

def bodyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 5 (s.indices 5 + 2)
  let ix := Function.update ix 6 (s.indices 6 + 1)
  let re := Function.update s.registers 0 (-s.memory (s.indices 5))
  let re := Function.update re 1 (-s.memory (s.indices 5 + 1))
  let mem := Function.update s.memory (s.indices 5) (-s.memory (s.indices 5))
  {s with
    pc := 6
    indices := ix
    registers := re
    memory := Function.update mem (s.indices 5 + 1) (-s.memory (s.indices 5 + 1))}

theorem body_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 2 = 1) (hZero : s.registers 7 = 0) :
    execute correctionProgram 9 s = some (bodyState s) := by
  simp [execute, step, correctionProgram, hpc, hOne, hZero, bodyState,
    Nat.add_assoc, Function.update_idem]

theorem bodyState_pc_update (s : MachineState) (pc : ℕ) : bodyState {s with pc := pc} = bodyState s := rfl

theorem bodyState_frames (s : MachineState) :
    (bodyState s).pc = 6 ∧ (bodyState s).indices 5 = s.indices 5 + 2 ∧
      (bodyState s).indices 6 = s.indices 6 + 1 ∧
      (∀ i, i ≠ 5 → i ≠ 6 → (bodyState s).indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → (bodyState s).registers i = s.registers i) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [bodyState]
  · simp [bodyState]
  · intro i hi5 hi6
    simp [bodyState, Function.update_of_ne hi5, Function.update_of_ne hi6]
  · intro i hi
    simp [bodyState, Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1)]

def negativeWord (p : Polynomial ℂ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (-p.coeff (i / 2)).re else (-p.coeff (i / 2)).im

theorem negativeWord_even (p : Polynomial ℂ) (i : ℕ) :
    negativeWord p (2 * i) = -(p.coeff i).re := by simp [negativeWord, Nat.mul_comm]

theorem negativeWord_odd (p : Polynomial ℂ) (i : ℕ) :
    negativeWord p (2 * i + 1) = -(p.coeff i).im := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [negativeWord, hd, hm]

theorem memory_pair (memory : ℕ → ℝ) (base j : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory base (2 * (j + 1)) values =
      Function.update (Function.update (memoryBlockWrite memory base (2 * j) values)
        (base + 2 * j) (values (2 * j))) (base + 2 * j + 1) (values (2 * j + 1)) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
    memoryBlockWrite_succ, memoryBlockWrite_succ]
  simp only [Nat.add_assoc]

structure LoopInvariant (K base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = K
  counter : s.indices 6 = j
  pointer : s.indices 5 = base + 2 * j
  one : s.indices 2 = 1
  zeroIndex : s.indices 3 = 0
  zeroReal : s.registers 7 = 0
  twoReal : s.registers 8 = 2
  memory : s.memory = memoryBlockWrite initial.memory base (2 * j) (negativeWord p)
  indices : ∀ i, 7 ≤ i → s.indices i = initial.indices i
  registers : ∀ i, 9 ≤ i → s.registers i = initial.registers i

theorem LoopInvariant.pc_update {K base j : ℕ} {p : Polynomial ℂ} {initial s : MachineState}
    (h : LoopInvariant K base p initial j s) (pc : ℕ) :
    LoopInvariant K base p initial j {s with pc := pc} :=
  ⟨h.count, h.counter, h.pointer, h.one, h.zeroIndex, h.zeroReal, h.twoReal,
    h.memory, h.indices, h.registers⟩

theorem readyState_invariant (K base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hCount : initial.indices 0 = K) (hBase : initial.indices 15 = base) :
    LoopInvariant K base p initial 0 (readyState initial) := by
  constructor
  · simpa [readyState] using hCount
  · simp [readyState]
  · simp [readyState, hBase]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState]
  · simp [readyState, memoryBlockWrite_zero]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 5), Function.update_of_ne (by omega : i ≠ 6)]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 7), Function.update_of_ne (by omega : i ≠ 8)]

theorem invariant_next {K base j : ℕ} {p : Polynomial ℂ} {initial s : MachineState}
    (h : LoopInvariant K base p initial j s) (hj : j < K)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    LoopInvariant K base p initial (j + 1) (bodyState s) := by
  have h0 : s.memory (base + 2 * j) = initial.memory (base + 2 * j) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have h1 : s.memory (base + 2 * j + 1) = initial.memory (base + 2 * j + 1) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have hRe : s.memory (s.indices 5) = (p.coeff j).re := by
    simpa [readComplex, h.pointer, h0] using congrArg Complex.re (hWords j hj)
  have hIm : s.memory (s.indices 5 + 1) = (p.coeff j).im := by
    simpa [readComplex, h.pointer, h1] using congrArg Complex.im (hWords j hj)
  obtain ⟨_hPc, hPointer, hCounter, hI, hR⟩ := bodyState_frames s
  constructor
  · exact (hI 0 (by decide) (by decide)).trans h.count
  · rw [hCounter, h.counter]
  · rw [hPointer, h.pointer]
    omega
  · exact (hI 2 (by decide) (by decide)).trans h.one
  · exact (hI 3 (by decide) (by decide)).trans h.zeroIndex
  · exact (hR 7 (by decide)).trans h.zeroReal
  · exact (hR 8 (by decide)).trans h.twoReal
  · change Function.update (Function.update s.memory (s.indices 5) (-s.memory (s.indices 5)))
      (s.indices 5 + 1) (-s.memory (s.indices 5 + 1)) = _
    rw [hRe, hIm, h.memory, h.pointer, memory_pair, negativeWord_even, negativeWord_odd]
  · intro i hi
    exact (hI i (by omega) (by omega)).trans (h.indices i hi)
  · intro i hi
    exact (hR i (by omega)).trans (h.registers i hi)

theorem negative_loop (K base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i)
    (remaining j : ℕ) (s : MachineState) (hSum : j + remaining = K)
    (hpc : s.pc = 6) (h : LoopInvariant K base p initial j s) :
    ∃ final, execute correctionProgram (10 * remaining + 1) s = some final ∧
      final.pc = 16 ∧ LoopInvariant K base p initial K final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = K := by omega
    refine ⟨{s with pc := 16}, ?_, rfl, ?_⟩
    · simp [execute, step, correctionProgram, hpc, h.counter, h.count, hj]
    · simpa only [hj] using h.pc_update 16
  | succ remaining ih =>
    have hj : j < K := by omega
    have hGuard : execute correctionProgram 1 s = some {s with pc := 7} := by
      simp [execute, step, correctionProgram, hpc, h.counter, h.count, hj]
    have hBody : execute correctionProgram 9 {s with pc := 7} = some (bodyState s) := by
      simpa only [bodyState_pc_update] using body_execute {s with pc := 7} rfl h.one h.zeroReal
    have hPrefix := NLAScalarTrialSelector.execute_trans _ 1 9 s {s with pc := 7} _ hGuard hBody
    obtain ⟨final, hRun, hPc, hInv⟩ := ih (j + 1) (bodyState s) (by omega) rfl (invariant_next h hj hWords)
    refine ⟨final, ?_, hPc, hInv⟩
    have hClock : 10 * (remaining + 1) + 1 = 10 + (10 * remaining + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 10 (10 * remaining + 1) s _ final hPrefix hRun

def finishState (s : MachineState) : MachineState :=
  let value := s.memory (s.indices 15) + s.registers 8
  {s with
    pc := 20
    registers := Function.update s.registers 0 value
    memory := Function.update s.memory (s.indices 15) value}

theorem finish_empty_execute (s : MachineState) (hpc : s.pc = 16)
    (hZero : s.indices 3 = 0) (hCount : s.indices 0 = 0) :
    execute correctionProgram 1 s = some {s with pc := 20} := by
  simp [execute, step, correctionProgram, hpc, hZero, hCount]

theorem finish_positive_execute (s : MachineState) (hpc : s.pc = 16)
    (hZero : s.indices 3 = 0) (hPos : 0 < s.indices 0) :
    execute correctionProgram 4 s = some (finishState s) := by
  simp [execute, step, correctionProgram, hpc, hZero, hPos, finishState, Function.update_idem]

theorem read_negative_memory (memory : ℕ → ℝ) (base K i : ℕ) (p : Polynomial ℂ) (hi : i < K) :
    readComplex (memoryBlockWrite memory base (2 * K) (negativeWord p)) base i = -p.coeff i := by
  apply Complex.ext
  · change memoryBlockWrite memory base (2 * K) _ (base + 2 * i) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), negativeWord_even, Complex.neg_re]
  · change memoryBlockWrite memory base (2 * K) _ (base + (2 * i + 1)) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), negativeWord_odd, Complex.neg_im]

theorem constant_two_coeff (i : ℕ) : (2 : Polynomial ℂ).coeff i = if i = 0 then 2 else 0 := by
  rw [show (2 : Polynomial ℂ) = 1 + 1 by ring, coeff_add]
  by_cases hi : i = 0 <;> simp [coeff_one, hi] <;> ring

theorem positive_output_memory (K base : ℕ) (p : Polynomial ℂ) (memory : ℕ → ℝ)
    (hK : 0 < K) (hWords : ∀ i < K, readComplex memory base i = -p.coeff i) :
    ∀ i < K, readComplex (Function.update memory base (memory base + 2)) base i =
      (truncate K (2 - p)).coeff i := by
  intro i hi
  rw [truncate_coeff_below K (2 - p) i hi, coeff_sub, constant_two_coeff]
  by_cases hi0 : i = 0
  · subst i
    rw [if_pos rfl]
    have hRe : memory base = -(p.coeff 0).re := by
      simpa [readComplex] using congrArg Complex.re (hWords 0 hK)
    have hIm : memory (base + 1) = -(p.coeff 0).im := by
      simpa [readComplex] using congrArg Complex.im (hWords 0 hK)
    apply Complex.ext
    · simp [readComplex, hRe] <;> ring
    · simp [readComplex, hIm]
  · rw [if_neg hi0, zero_sub]
    apply Eq.trans _ (hWords i hi)
    apply Complex.ext
    · simp only [readComplex, Function.update_of_ne (by omega : base + 2 * i ≠ base)]
    · simp only [readComplex, Function.update_of_ne (by omega : base + 2 * i + 1 ≠ base)]

def correctionWork (K : ℕ) : ℕ := 10 * K + 8 + if K = 0 then 0 else 3

theorem correctionWork_bound (K : ℕ) : correctionWork K ≤ 10 * K + 11 := by
  unfold correctionWork
  split_ifs <;> omega

structure CorrectionOutput (K base : ℕ) (p : Polynomial ℂ) (initial final : MachineState) : Prop where
  count : final.indices 0 = K
  pointer : final.indices 5 = base + 2 * K
  counter : final.indices 6 = K
  coefficients : ∀ i < K, readComplex final.memory base i = (truncate K (2 - p)).coeff i
  support : (truncate K (2 - p)).degree < (K : WithBot ℕ)
  memory : ∀ addr, addr < base ∨ base + 2 * K ≤ addr → final.memory addr = initial.memory addr
  indices : ∀ i, 7 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 9 ≤ i → final.registers i = initial.registers i

/-- A fixed ordinary-memory linear correction, with every executed field,
memory, address, guard and increment instruction included in its exact clock.
An empty prefix has no memory read/write and costs exactly eight transitions. -/
theorem correctionProgram_correct (K base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hCount : initial.indices 0 = K) (hBase : initial.indices 15 = base)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    ∃ final, execute correctionProgram (correctionWork K) initial = some final ∧
      Halted correctionProgram final ∧ final.pc = 20 ∧ CorrectionOutput K base p initial final := by
  have hSetup := setup_execute initial hpc
  obtain ⟨negative, hLoop, hPc, hInv⟩ := negative_loop K base p initial hWords K 0
    (readyState initial) (by omega) rfl (readyState_invariant K base p initial hCount hBase)
  have hRunPrefix : execute correctionProgram (10 * K + 7) initial = some negative := by
    have hClock : 10 * K + 7 = 6 + (10 * K + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 6 (10 * K + 1) initial _ negative hSetup hLoop
  by_cases hK : K = 0
  · have hFinish := finish_empty_execute negative hPc hInv.zeroIndex (hInv.count.trans hK)
    have hRun : execute correctionProgram (correctionWork K) initial = some {negative with pc := 20} := by
      have hClock : correctionWork K = (10 * K + 7) + 1 := by simp [correctionWork, hK]
      rw [hClock]
      exact NLAScalarTrialSelector.execute_trans _ (10 * K + 7) 1 initial negative _ hRunPrefix hFinish
    refine ⟨{negative with pc := 20}, hRun, ?_, rfl, ?_⟩
    · simp [Halted, correctionProgram]
    · constructor
      · exact hInv.count
      · exact hInv.pointer
      · exact hInv.counter
      · intro i hi
        omega
      · exact truncate_degree K _
      · intro addr _
        change negative.memory addr = initial.memory addr
        rw [hInv.memory, hK]
        simp [memoryBlockWrite_zero]
      · exact hInv.indices
      · exact hInv.registers
  · have hPos : 0 < K := by omega
    have hFinish := finish_positive_execute negative hPc hInv.zeroIndex (by simpa [hInv.count] using hPos)
    have hRun : execute correctionProgram (correctionWork K) initial = some (finishState negative) := by
      have hClock : correctionWork K = (10 * K + 7) + 4 := by simp [correctionWork, hK]
      rw [hClock]
      exact NLAScalarTrialSelector.execute_trans _ (10 * K + 7) 4 initial negative _ hRunPrefix hFinish
    have hBaseCurrent : negative.indices 15 = base := (hInv.indices 15 (by decide)).trans hBase
    have hNegativeWords : ∀ i < K, readComplex negative.memory base i = -p.coeff i := by
      intro i hi
      rw [hInv.memory]
      exact read_negative_memory initial.memory base K i p hi
    refine ⟨finishState negative, hRun, ?_, rfl, ?_⟩
    · simp [Halted, correctionProgram, finishState]
    · constructor
      · exact hInv.count
      · exact hInv.pointer
      · exact hInv.counter
      · simpa only [finishState, hBaseCurrent, hInv.twoReal] using
          positive_output_memory K base p negative.memory hPos hNegativeWords
      · exact truncate_degree K _
      · intro addr hAddr
        have hNe : addr ≠ base := by rcases hAddr with h | h <;> omega
        change Function.update negative.memory (negative.indices 15) _ addr = initial.memory addr
        rw [hBaseCurrent, Function.update_of_ne hNe, hInv.memory]
        exact memoryBlockWrite_outside _ _ _ _ _ hAddr
      · exact hInv.indices
      · intro i hi
        simpa [finishState, Function.update_of_ne (by omega : i ≠ 0)] using hInv.registers i hi

theorem correctionProgram_in_caller (before after : Program) (stop : Instruction)
    (K base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hCount : initial.indices 0 = K) (hBase : initial.indices 15 = base)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    ∃ final, execute (embedProgram before correctionProgram after stop) (correctionWork K) initial = some final ∧
      (embedProgram before correctionProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 20 ∧ CorrectionOutput K base p initial final := by
  obtain ⟨final, hRun, hHalt, hPc, hOut⟩ :=
    correctionProgram_correct K base p {initial with pc := 0} rfl hCount hBase hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before correctionProgram after stop (correctionWork K)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨relocateState before.length final, hAll,
    embedProgram_halt_target before correctionProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, ?_⟩
  exact ⟨hOut.count, hOut.pointer, hOut.counter, hOut.coefficients,
    hOut.support, hOut.memory, hOut.indices, hOut.registers⟩

end NLANewtonCorrectionMachine

end
