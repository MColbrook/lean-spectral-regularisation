module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual in-place division of a complex coefficient table by a scalar.
The empty-table case permits a zero scalar and executes no division. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLAComplexPolynomialScale

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

def scaledPolynomial (p : Polynomial ℂ) (c : ℂ) : Polynomial ℂ := C c⁻¹ * p

theorem scaledPolynomial_coeff (p : Polynomial ℂ) (c : ℂ) (i : ℕ) :
    (scaledPolynomial p c).coeff i = p.coeff i / c := by
  simp [scaledPolynomial, coeff_C_mul, div_eq_mul_inv, mul_comm]

theorem scaledPolynomial_degree (p : Polynomial ℂ) (c : ℂ) (K : ℕ)
    (hp : p.degree < (K : WithBot ℕ)) : (scaledPolynomial p c).degree < (K : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [scaledPolynomial_coeff, (degree_lt_iff_coeff_zero p K).1 hp i hi, zero_div]

theorem scaledPolynomial_monic (p : Polynomial ℂ) (hp : p ≠ 0) :
    (scaledPolynomial p p.leadingCoeff).Monic := by
  simpa [scaledPolynomial, mul_comm] using monic_mul_leadingCoeff_inv hp

theorem scaledPolynomial_recovery (p : Polynomial ℂ) (c : ℂ) (K : ℕ)
    (hp : p.degree < (K : WithBot ℕ)) (hScalar : K = 0 ∨ c ≠ 0) :
    C c * scaledPolynomial p c = p := by
  rcases hScalar with hK | hc
  · have hp0 : p = 0 := by
      ext i
      exact (degree_lt_iff_coeff_zero p 0).1 (by simpa [hK] using hp) i (Nat.zero_le i)
    simp [hp0, scaledPolynomial]
  · rw [scaledPolynomial, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

def scaleProgram : Program := [
  .mul 6 8 8 1,
  .mul 7 9 9 2,
  .add 6 6 7 3,
  .indexLiteral 2 1 4,
  .indexLiteral 6 0 5,
  .indexAdd 5 15 6 6,
  .indexBranchLT 6 16 7 24,
  .read 0 5 8,
  .indexAdd 5 5 2 9,
  .read 1 5 10,
  .indexSub 5 5 2 11,
  .mul 2 0 8 12,
  .mul 3 1 9 13,
  .add 2 2 3 14,
  .mul 3 1 8 15,
  .mul 4 0 9 16,
  .sub 3 3 4 17,
  .div 0 2 6 18,
  .div 1 3 6 19,
  .write 5 0 20,
  .indexAdd 5 5 2 21,
  .write 5 1 22,
  .indexAdd 5 5 2 23,
  .indexAdd 6 6 2 6,
  .halt]

theorem scaleProgram_length : scaleProgram.length = 25 := by decide

theorem scaleProgram_keeps_input_count : programKeepsIndex scaleProgram 0 := by
  unfold programKeepsIndex
  decide

theorem scaleProgram_keeps_degree : programKeepsIndex scaleProgram 1 := by
  unfold programKeepsIndex
  decide

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update s.indices 2 1) 6 0) 5 (s.indices 15)
    registers := Function.update (Function.update (Function.update s.registers
      6 (s.registers 8 * s.registers 8)) 7 (s.registers 9 * s.registers 9))
      6 (s.registers 8 * s.registers 8 + s.registers 9 * s.registers 9)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scaleProgram 6 s = some (readyState s) := by
  simp [execute, step, scaleProgram, hpc, readyState]

def loadedState (s : MachineState) : MachineState :=
  {s with
    pc := 11
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 5)))
      1 (s.memory (s.indices 5 + 1))}

theorem load_execute (s : MachineState) (hpc : s.pc = 7) (hOne : s.indices 2 = 1) :
    execute scaleProgram 4 s = some (loadedState s) := by
  simp [execute, step, scaleProgram, hpc, hOne, loadedState]

def fieldState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 2 (s.registers 0 * s.registers 8)
  let re := Function.update re 3 (s.registers 1 * s.registers 9)
  let re := Function.update re 2 (s.registers 0 * s.registers 8 + s.registers 1 * s.registers 9)
  let re := Function.update re 3 (s.registers 1 * s.registers 8)
  let re := Function.update re 4 (s.registers 0 * s.registers 9)
  let re := Function.update re 3 (s.registers 1 * s.registers 8 - s.registers 0 * s.registers 9)
  let re := Function.update re 0 ((s.registers 0 * s.registers 8 + s.registers 1 * s.registers 9) / s.registers 6)
  {s with
    pc := 19
    registers := Function.update re 1
      ((s.registers 1 * s.registers 8 - s.registers 0 * s.registers 9) / s.registers 6)}

theorem field_execute (s : MachineState) (hpc : s.pc = 11) (hDen : s.registers 6 ≠ 0) :
    execute scaleProgram 8 s = some (fieldState s) := by
  simp [execute, step, scaleProgram, hpc, hDen, fieldState]

def storedState (s : MachineState) : MachineState :=
  {s with
    pc := 23
    indices := Function.update s.indices 5 (s.indices 5 + 2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0))
      (s.indices 5 + 1) (s.registers 1)}

theorem store_execute (s : MachineState) (hpc : s.pc = 19) (hOne : s.indices 2 = 1) :
    execute scaleProgram 4 s = some (storedState s) := by
  simp [execute, step, scaleProgram, hpc, hOne, storedState, Nat.add_assoc, Function.update_idem]

def bodyState (s : MachineState) : MachineState := storedState (fieldState (loadedState s))

theorem body_execute (s : MachineState) (hpc : s.pc = 7) (hOne : s.indices 2 = 1)
    (hDen : s.registers 6 ≠ 0) : execute scaleProgram 16 s = some (bodyState s) := by
  have hLoad := load_execute s hpc hOne
  have hField := field_execute (loadedState s) rfl (by simpa [loadedState] using hDen)
  have hOne' : (fieldState (loadedState s)).indices 2 = 1 := by simpa [fieldState, loadedState] using hOne
  have hStore := store_execute (fieldState (loadedState s)) rfl hOne'
  exact NLAScalarTrialSelector.execute_trans _ 12 4 s (fieldState (loadedState s)) (bodyState s)
    (NLAScalarTrialSelector.execute_trans _ 4 8 s (loadedState s) _ hLoad hField) hStore

theorem bodyState_pc_update (s : MachineState) (pc : ℕ) :
    bodyState {s with pc := pc} = bodyState s := rfl

theorem bodyState_memory (s : MachineState) (c : ℂ) (hScalar : leadingValue s = c)
    (hDen : s.registers 6 = squaredModulus c) :
    (bodyState s).memory = Function.update (Function.update s.memory (s.indices 5)
      ((readComplex s.memory (s.indices 5) 0) / c).re) (s.indices 5 + 1)
      ((readComplex s.memory (s.indices 5) 0) / c).im := by
  have hRe : s.registers 8 = c.re := congrArg Complex.re hScalar
  have hIm : s.registers 9 = c.im := congrArg Complex.im hScalar
  simp [bodyState, storedState, fieldState, loadedState, readComplex, hRe, hIm, hDen,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, squaredModulus, add_div, sub_div]

theorem bodyState_frames (s : MachineState) :
    (bodyState s).pc = 23 ∧ (bodyState s).indices 5 = s.indices 5 + 2 ∧
      (∀ i, i ≠ 5 → (bodyState s).indices i = s.indices i) ∧
      (∀ i, 5 ≤ i → (bodyState s).registers i = s.registers i) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [bodyState, storedState, fieldState, loadedState]
  · intro i hi
    simp [bodyState, storedState, fieldState, loadedState, Function.update_of_ne hi]
  · intro i hi
    simp [bodyState, storedState, fieldState, loadedState,
      Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4)]

def scaleWord (p : Polynomial ℂ) (c : ℂ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (p.coeff (i / 2) / c).re else (p.coeff (i / 2) / c).im

theorem scaleWord_even (p : Polynomial ℂ) (c : ℂ) (i : ℕ) :
    scaleWord p c (2 * i) = (p.coeff i / c).re := by simp [scaleWord, Nat.mul_comm]

theorem scaleWord_odd (p : Polynomial ℂ) (c : ℂ) (i : ℕ) :
    scaleWord p c (2 * i + 1) = (p.coeff i / c).im := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [scaleWord, hd, hm]

theorem scaleMemory_pair (memory : ℕ → ℝ) (base j : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory base (2 * (j + 1)) values =
      Function.update (Function.update (memoryBlockWrite memory base (2 * j) values)
        (base + 2 * j) (values (2 * j))) (base + 2 * j + 1) (values (2 * j + 1)) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
    memoryBlockWrite_succ, memoryBlockWrite_succ]
  simp only [Nat.add_assoc]

structure ScaleInvariant (K base : ℕ) (p : Polynomial ℂ) (c : ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  counter : s.indices 6 = j
  pointer : s.indices 5 = base + 2 * j
  one : s.indices 2 = 1
  count : s.indices 16 = K
  scalar : leadingValue s = c
  denominator : s.registers 6 = squaredModulus c
  memory : s.memory = memoryBlockWrite initial.memory base (2 * j) (scaleWord p c)
  indices : ∀ i, 7 ≤ i → s.indices i = initial.indices i
  registers : ∀ i, 8 ≤ i → s.registers i = initial.registers i

def incrementedState (s : MachineState) : MachineState :=
  {s with pc := 6, indices := Function.update s.indices 6 (s.indices 6 + 1)}

theorem increment_execute (s : MachineState) (hpc : s.pc = 23) (hOne : s.indices 2 = 1) :
    execute scaleProgram 1 s = some (incrementedState s) := by
  simp [execute, step, scaleProgram, hpc, hOne, incrementedState]

theorem ScaleInvariant.pc_update {K base : ℕ} {p : Polynomial ℂ} {c : ℂ}
    {initial s : MachineState} {j : ℕ} (h : ScaleInvariant K base p c initial j s) (pc : ℕ) :
    ScaleInvariant K base p c initial j {s with pc := pc} :=
  ⟨h.counter, h.pointer, h.one, h.count, h.scalar, h.denominator, h.memory, h.indices, h.registers⟩

theorem scaleInvariant_next {K base j : ℕ} {p : Polynomial ℂ} {c : ℂ} {initial s : MachineState}
    (h : ScaleInvariant K base p c initial j s) (hj : j < K)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    ScaleInvariant K base p c initial (j + 1) (incrementedState (bodyState s)) := by
  have h0 : s.memory (base + 2 * j) = initial.memory (base + 2 * j) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have h1 : s.memory (base + 2 * j + 1) = initial.memory (base + 2 * j + 1) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have hRead : readComplex s.memory (s.indices 5) 0 = p.coeff j := by
    simpa [readComplex, h.pointer, h0, h1] using hWords j hj
  obtain ⟨_hpc, hPtr, hI, hR⟩ := bodyState_frames s
  constructor
  · simp [incrementedState, hI 6 (by decide), h.counter]
  · simp only [incrementedState, Function.update_of_ne (by decide : 5 ≠ 6), hPtr, h.pointer]
    omega
  · simpa [incrementedState] using (hI 2 (by decide)).trans h.one
  · simpa [incrementedState] using (hI 16 (by decide)).trans h.count
  · simpa [leadingValue, incrementedState, hR 8 (by decide), hR 9 (by decide)] using h.scalar
  · exact (hR 6 (by decide)).trans h.denominator
  · change (bodyState s).memory = _
    rw [bodyState_memory s c h.scalar h.denominator, hRead, h.memory, h.pointer]
    rw [scaleMemory_pair, scaleWord_even, scaleWord_odd]
  · intro i hi
    simpa [incrementedState, Function.update_of_ne (by omega : i ≠ 6)] using
      (hI i (by omega)).trans (h.indices i hi)
  · intro i hi
    exact (hR i (by omega)).trans (h.registers i hi)

theorem scale_loop (K base : ℕ) (p : Polynomial ℂ) (c : ℂ) (initial : MachineState)
    (hScalar : K = 0 ∨ c ≠ 0)
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i)
    (remaining j : ℕ) (s : MachineState) (hCount : j + remaining = K)
    (hpc : s.pc = 6) (h : ScaleInvariant K base p c initial j s) :
    ∃ final, execute scaleProgram (18 * remaining + 1) s = some final ∧ final.pc = 24 ∧
      ScaleInvariant K base p c initial K final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = K := by omega
    subst j
    refine ⟨{s with pc := 24}, ?_, rfl, h.pc_update 24⟩
    simp [execute, step, scaleProgram, hpc, h.counter, h.count]
  | succ remaining ih =>
    have hj : j < K := by omega
    have hc : c ≠ 0 := by rcases hScalar with hK | hc; omega; exact hc
    have hDen : s.registers 6 ≠ 0 := by
      rw [h.denominator]
      exact ne_of_gt ((squaredModulus_pos_iff c).2 hc)
    have hGuard : execute scaleProgram 1 s = some {s with pc := 7} := by
      simp [execute, step, scaleProgram, hpc, h.counter, h.count, hj]
    have hBody : execute scaleProgram 16 {s with pc := 7} = some (bodyState s) := by
      simpa only [bodyState_pc_update] using body_execute {s with pc := 7} rfl h.one hDen
    have hOneBody : (bodyState s).indices 2 = 1 := ((bodyState_frames s).2.2.1 2 (by decide)).trans h.one
    have hIncrement := increment_execute (bodyState s) rfl hOneBody
    have hNext := scaleInvariant_next h hj hWords
    obtain ⟨final, hRest, hExit, hInv⟩ := ih (j + 1) (incrementedState (bodyState s)) (by omega) rfl hNext
    have hPrefix : execute scaleProgram 18 s = some (incrementedState (bodyState s)) :=
      NLAScalarTrialSelector.execute_trans _ 17 1 s (bodyState s) _
        (NLAScalarTrialSelector.execute_trans _ 1 16 s {s with pc := 7} _ hGuard hBody) hIncrement
    refine ⟨final, ?_, hExit, hInv⟩
    have hClock : 18 * (remaining + 1) + 1 = 18 + (18 * remaining + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 18 (18 * remaining + 1) s _ final hPrefix hRest

theorem readyState_invariant (K base : ℕ) (p : Polynomial ℂ) (c : ℂ) (initial : MachineState)
    (hBase : initial.indices 15 = base) (hCount : initial.indices 16 = K)
    (hScalar : leadingValue initial = c) : ScaleInvariant K base p c initial 0 (readyState initial) := by
  have hRe : initial.registers 8 = c.re := congrArg Complex.re hScalar
  have hIm : initial.registers 9 = c.im := congrArg Complex.im hScalar
  constructor
  · simp [readyState]
  · simp [readyState, hBase]
  · simp [readyState]
  · simpa [readyState] using hCount
  · simpa [leadingValue, readyState] using hScalar
  · simp [readyState, hRe, hIm, squaredModulus]
  · simp [readyState, memoryBlockWrite_zero]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 2),
      Function.update_of_ne (by omega : i ≠ 5), Function.update_of_ne (by omega : i ≠ 6)]
  · intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 6), Function.update_of_ne (by omega : i ≠ 7)]

theorem read_scaled_memory (memory : ℕ → ℝ) (base K i : ℕ) (p : Polynomial ℂ) (c : ℂ) (hi : i < K) :
    readComplex (memoryBlockWrite memory base (2 * K) (scaleWord p c)) base i =
      (scaledPolynomial p c).coeff i := by
  rw [scaledPolynomial_coeff]
  apply Complex.ext
  · change memoryBlockWrite memory base (2 * K) _ (base + 2 * i) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), scaleWord_even]
  · change memoryBlockWrite memory base (2 * K) _ (base + (2 * i + 1)) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), scaleWord_odd]

/-- A full scalar division table, with both field divisions guarded in every
nonempty iteration and all memory/address/control instructions charged. -/
theorem scaleProgram_correct (K base : ℕ) (p : Polynomial ℂ) (c : ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 15 = base) (hCount : initial.indices 16 = K)
    (hInput : leadingValue initial = c) (hScalar : K = 0 ∨ c ≠ 0)
    (hp : p.degree < (K : WithBot ℕ))
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    ∃ final, execute scaleProgram (18 * K + 7) initial = some final ∧ Halted scaleProgram final ∧
      final.pc = 24 ∧ final.indices 16 = K ∧ final.indices 5 = base + 2 * K ∧
      final.indices 6 = K ∧ leadingValue final = c ∧
      (∀ i < K, readComplex final.memory base i = (scaledPolynomial p c).coeff i) ∧
      (scaledPolynomial p c).degree < (K : WithBot ℕ) ∧ C c * scaledPolynomial p c = p ∧
      (∀ addr, addr < base ∨ base + 2 * K ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 7 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧
      final.indices 0 = initial.indices 0 ∧ final.indices 1 = initial.indices 1 := by
  have hSetup := setup_execute initial hpc
  obtain ⟨final, hLoop, hPc, hInv⟩ := scale_loop K base p c initial hScalar hWords K 0 (readyState initial)
    (by omega) rfl (readyState_invariant K base p c initial hBase hCount hInput)
  have hRun : execute scaleProgram (18 * K + 7) initial = some final := by
    have hClock : 18 * K + 7 = 6 + (18 * K + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 6 (18 * K + 1) initial (readyState initial) final hSetup hLoop
  refine ⟨final, hRun, ?_, hPc, hInv.count, hInv.pointer, hInv.counter, hInv.scalar,
    ?_, scaledPolynomial_degree p c K hp, scaledPolynomial_recovery p c K hp hScalar,
    ?_, hInv.indices, hInv.registers,
    execute_keeps_index _ 0 _ initial final scaleProgram_keeps_input_count hRun,
    execute_keeps_index _ 1 _ initial final scaleProgram_keeps_degree hRun⟩
  · simp [Halted, hPc, scaleProgram]
  · intro i hi
    rw [hInv.memory]
    exact read_scaled_memory initial.memory base K i p c hi
  · intro addr hAddr
    rw [hInv.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ hAddr

theorem scaleProgram_in_caller (before after : Program) (stop : Instruction)
    (K base : ℕ) (p : Polynomial ℂ) (c : ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hBase : initial.indices 15 = base) (hCount : initial.indices 16 = K)
    (hInput : leadingValue initial = c) (hScalar : K = 0 ∨ c ≠ 0)
    (hp : p.degree < (K : WithBot ℕ))
    (hWords : ∀ i < K, readComplex initial.memory base i = p.coeff i) :
    ∃ final, execute (embedProgram before scaleProgram after stop) (18 * K + 7) initial = some final ∧
      (embedProgram before scaleProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 24 ∧ final.indices 16 = K ∧ final.indices 5 = base + 2 * K ∧
      final.indices 6 = K ∧ leadingValue final = c ∧
      (∀ i < K, readComplex final.memory base i = (scaledPolynomial p c).coeff i) ∧
      (scaledPolynomial p c).degree < (K : WithBot ℕ) ∧ C c * scaledPolynomial p c = p ∧
      (∀ addr, addr < base ∨ base + 2 * K ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 7 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧
      final.indices 0 = initial.indices 0 ∧ final.indices 1 = initial.indices 1 := by
  obtain ⟨final, hRun, hHalt, hPc, hCountOut, hPointer, hCounter, hLeading,
      hOutput, hDegree, hRecovery, hMemory, hIndices, hRegisters, hN, hD⟩ :=
    scaleProgram_correct K base p c {initial with pc := 0} rfl hBase hCount hInput hScalar hp hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before scaleProgram after stop (18 * K + 7)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final, hAll,
    embedProgram_halt_target before scaleProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, hCountOut, hPointer, hCounter, hLeading,
    hOutput, hDegree, hRecovery, hMemory, hIndices, hRegisters, hN, hD⟩

end NLAComplexPolynomialScale

end
