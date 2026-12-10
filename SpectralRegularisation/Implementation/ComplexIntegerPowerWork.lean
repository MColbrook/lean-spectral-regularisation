module

public import SpectralRegularisation.Implementation.NaturalDecoderWork

@[expose] public section

/-! Exact complex natural powers by the decoder's actual width/MSB scan.
The only division is by the initialized real constant two. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAComplexIntegerPower

open DeterministicSpectralRegularisation NLANaturalDecoder

def powerProgram : Program := [
  .literal 1 1 1,.literal 2 2 2,
  .indexLiteral 0 0 3,.indexLiteral 1 0 4,.indexLiteral 2 0 5,
  .indexLiteral 3 1 6,.indexLiteral 4 2 7,
  .branchLT 0 1 10 8,.add 1 1 1 9,.indexAdd 0 0 3 7,
  .literal 4 1 11,.literal 6 0 12,
  .indexBranchLT 2 0 13 31,.div 3 1 2 14,
  .mul 8 4 4 15,.mul 9 6 6 16,.mul 10 4 6 17,.sub 4 8 9 18,.add 6 10 10 19,
  .indexMul 1 1 4 20,.branchLT 0 3 29 21,.sub 0 0 3 22,.indexAdd 1 1 3 23,
  .mul 8 4 5 24,.mul 9 6 7 25,.mul 10 4 7 26,.mul 11 6 5 27,.sub 4 8 9 28,.add 6 10 11 29,
  .copy 1 3 30,.indexSub 0 0 3 12,.halt]

theorem powerProgram_length : powerProgram.length = 32 := by decide

def inputValue (s : MachineState) : ℂ := Complex.mk (s.registers 5) (s.registers 7)
def accumulatorValue (s : MachineState) : ℂ := Complex.mk (s.registers 4) (s.registers 6)

def powerReady (s : MachineState) : MachineState :=
  {s with pc := 12,registers := Function.update (Function.update s.registers 4 1) 6 0}

def squareState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 8 (s.registers 4*s.registers 4)
  let re := Function.update re 9 (s.registers 6*s.registers 6)
  let re := Function.update re 10 (s.registers 4*s.registers 6)
  let re := Function.update re 4 (s.registers 4*s.registers 4-s.registers 6*s.registers 6)
  {s with pc := 19,registers := Function.update re 6 (s.registers 4*s.registers 6+s.registers 4*s.registers 6)}

def multiplyState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 8 (s.registers 4*s.registers 5)
  let re := Function.update re 9 (s.registers 6*s.registers 7)
  let re := Function.update re 10 (s.registers 4*s.registers 7)
  let re := Function.update re 11 (s.registers 6*s.registers 5)
  let re := Function.update re 4 (s.registers 4*s.registers 5-s.registers 6*s.registers 7)
  {s with pc := 29,registers := Function.update re 6 (s.registers 4*s.registers 7+s.registers 6*s.registers 5)}

theorem width_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute powerProgram 7 s = some (widthReady s) := by
  simp [execute,step,powerProgram,hpc,widthReady]

theorem width_double_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 3 = 1) (hNeed : ¬s.registers 0 < s.registers 1) :
    execute powerProgram 3 s = some (widthDoubled s) := by
  simp [execute,step,powerProgram,hpc,hOne,hNeed,widthDoubled]

theorem width_loop (q : ℕ) (initial : MachineState) (remaining j : ℕ) (s : MachineState)
    (hSum : j+remaining = Nat.clog 2 (q+1)) (hpc : s.pc = 7) (h : WidthInv q initial j s) :
    ∃ final, execute powerProgram (3*remaining+1) s = some final ∧
      final.pc = 10 ∧ WidthInv q initial (Nat.clog 2 (q+1)) final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = Nat.clog 2 (q+1) := by omega
    have hLess : s.registers 0 < s.registers 1 := by
      rw [h.encoded,h.width,hj]
      exact_mod_cast width_limit q
    let final : MachineState := {s with pc := 10}
    refine ⟨final,?_,rfl,?_⟩
    · simp [execute,step,powerProgram,hpc,hLess,final]
    · simpa only [hj] using h
  | succ remaining ih =>
    have hj : j < Nat.clog 2 (q+1) := by omega
    have hNeed : ¬s.registers 0 < s.registers 1 := by
      rw [h.encoded,h.width]
      exact not_lt.mpr (by exact_mod_cast width_before q j hj)
    have hStep := width_double_execute s hpc h.one hNeed
    have hInv := widthDoubled_invariant q j initial s h
    obtain ⟨final,hTail,hPc,hFinal⟩ := ih (j+1) (widthDoubled s) (by omega) rfl hInv
    refine ⟨final,?_,hPc,hFinal⟩
    rw [show 3*(remaining+1)+1 = 3+(3*remaining+1) by omega,execute_add,hStep,Option.bind_some]
    exact hTail

theorem powerReady_execute (s : MachineState) (hpc : s.pc = 10) :
    execute powerProgram 2 s = some (powerReady s) := by
  simp [execute,step,powerProgram,hpc,powerReady]

theorem square_execute (s : MachineState) (hpc : s.pc = 14) :
    execute powerProgram 5 s = some (squareState s) := by
  simp [execute,step,powerProgram,hpc,squareState]

theorem multiply_execute (s : MachineState) (hpc : s.pc = 23) :
    execute powerProgram 6 s = some (multiplyState s) := by
  simp [execute,step,powerProgram,hpc,multiplyState]

theorem accumulator_square (s : MachineState) :
    accumulatorValue (squareState s) = accumulatorValue s*accumulatorValue s := by
  apply Complex.ext <;> simp [accumulatorValue,squareState,Complex.mul_re,Complex.mul_im] <;> ring

theorem accumulator_multiply (s : MachineState) :
    accumulatorValue (multiplyState s) = accumulatorValue s*inputValue s := by
  apply Complex.ext <;> simp [accumulatorValue,inputValue,multiplyState,Complex.mul_re,Complex.mul_im]

structure PowerCommon (initial s : MachineState) : Prop where
  zero : s.indices 2 = 0
  one : s.indices 3 = 1
  two : s.indices 4 = 2
  realTwo : s.registers 2 = 2
  metadata : ∀ i, 5 ≤ i → s.indices i = initial.indices i
  highRegisters : ∀ i, 12 ≤ i → s.registers i = initial.registers i
  memoryFrame : s.memory = initial.memory
  baseRe : s.registers 5 = initial.registers 5
  baseIm : s.registers 7 = initial.registers 7

structure PowerInv (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState) : Prop
    extends PowerCommon initial s where
  fuel : s.indices 0 = remaining
  width : s.registers 1 = (2:ℝ)^remaining
  reconstruction : (q:ℝ) = (s.indices 1:ℝ)*s.registers 1+s.registers 0
  lower : 0 ≤ s.registers 0
  upper : s.registers 0 < (2:ℝ)^remaining
  accumulator : accumulatorValue s = inputValue initial^s.indices 1

theorem powerReady_invariant (q : ℕ) (initial s : MachineState)
    (h : WidthInv q initial (Nat.clog 2 (q+1)) s) :
    PowerInv q initial (Nat.clog 2 (q+1)) (powerReady s) := by
  have hb := width_to_bits q initial s h
  refine {
    zero := hb.zero
    one := hb.one
    two := hb.two
    realTwo := ?_
    metadata := hb.metadata
    highRegisters := ?_
    memoryFrame := hb.memoryFrame
    baseRe := ?_
    baseIm := ?_
    fuel := hb.fuel
    width := ?_
    reconstruction := ?_
    lower := ?_
    upper := ?_
    accumulator := ?_
  }
  · simpa [powerReady] using hb.realTwo
  · intro i hi
    simp only [powerReady,Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 6)]
    exact hb.highRegisters i (by omega)
  · simpa [powerReady] using hb.highRegisters 5 (by decide)
  · simpa [powerReady] using hb.highRegisters 7 (by decide)
  · simpa [powerReady] using hb.width
  · simpa [powerReady] using hb.reconstruction
  · simpa [powerReady] using hb.lower
  · simpa [powerReady] using hb.upper
  · change Complex.mk 1 0 = inputValue initial^s.indices 1
    rw [h.accum]
    rfl

def lowPower (s : MachineState) (remaining : ℕ) : MachineState :=
  let divided : MachineState := {s with registers := Function.update s.registers 3 (s.registers 1/2)}
  let squared := squareState divided
  let re := Function.update squared.registers 1 (s.registers 1/2)
  let ix := Function.update s.indices 1 (2*s.indices 1)
  {squared with pc := 12,registers := re,indices := Function.update ix 0 remaining}

def highPower (s : MachineState) (remaining : ℕ) : MachineState :=
  let divided : MachineState := {s with registers := Function.update s.registers 3 (s.registers 1/2)}
  let squared := squareState divided
  let subtracted : MachineState := {squared with registers := Function.update squared.registers 0 (s.registers 0-s.registers 1/2)}
  let multiplied := multiplyState subtracted
  let re := Function.update multiplied.registers 1 (s.registers 1/2)
  let ix := Function.update s.indices 1 (2*s.indices 1+1)
  {multiplied with pc := 12,registers := re,indices := Function.update ix 0 remaining}

theorem lowPower_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 12)
    (hFuel : s.indices 0 = remaining+1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hLow : s.registers 0 < s.registers 1/2) :
    execute powerProgram 11 s = some (lowPower s remaining) := by
  simp [execute,step,powerProgram,hpc,hFuel,hZero,hOne,hTwo,hRealTwo,hLow,
    lowPower,squareState,Nat.mul_comm]

theorem highPower_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 12)
    (hFuel : s.indices 0 = remaining+1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hHigh : ¬s.registers 0 < s.registers 1/2) :
    execute powerProgram 19 s = some (highPower s remaining) := by
  let divided : MachineState := {s with pc := 14,registers := Function.update s.registers 3 (s.registers 1/2)}
  have hHead : execute powerProgram 2 s = some divided := by
    simp [execute,step,powerProgram,hpc,hFuel,hZero,hRealTwo,divided]
  have hSquare := square_execute divided rfl
  let entered : MachineState := {squareState divided with
    pc := 23
    indices := Function.update s.indices 1 (2*s.indices 1+1)
    registers := Function.update (squareState divided).registers 0 (s.registers 0-s.registers 1/2)}
  have hEnter : execute powerProgram 4 (squareState divided) = some entered := by
    simp [execute,step,powerProgram,squareState,divided,hTwo,hOne,hHigh,entered,Nat.mul_comm]
  have hMultiply := multiply_execute entered rfl
  have hFinish : execute powerProgram 2 (multiplyState entered) = some (highPower s remaining) := by
    simp [execute,step,powerProgram,multiplyState,squareState,entered,divided,highPower,hFuel,hOne,Nat.mul_comm]
  have e0 := NLAScalarTrialSelector.execute_trans _ 2 5 s divided _ hHead hSquare
  have e1 := NLAScalarTrialSelector.execute_trans _ (2+5) 4 s _ entered e0 hEnter
  have e2 := NLAScalarTrialSelector.execute_trans _ (2+5+4) 6 s entered _ e1 hMultiply
  exact NLAScalarTrialSelector.execute_trans _ (2+5+4+6) 2 s _ _ e2 hFinish

theorem lowPower_accumulator (s : MachineState) (remaining : ℕ) :
    accumulatorValue (lowPower s remaining) = accumulatorValue s^2 := by
  calc
    _ = accumulatorValue (squareState s) := by simp [lowPower,accumulatorValue,squareState]
    _ = _ := by rw [accumulator_square,pow_two]

theorem highPower_accumulator (s : MachineState) (remaining : ℕ) :
    accumulatorValue (highPower s remaining) = accumulatorValue s^2*inputValue s := by
  calc
    _ = accumulatorValue (multiplyState (squareState s)) := by simp [highPower,accumulatorValue,squareState,multiplyState]
    _ = accumulatorValue (squareState s)*inputValue (squareState s) := accumulator_multiply _
    _ = _ := by rw [accumulator_square,pow_two]; simp [inputValue,squareState]

theorem half_width (remaining : ℕ) (s : MachineState) (h : s.registers 1 = (2:ℝ)^(remaining+1)) :
    s.registers 1/2 = (2:ℝ)^remaining := by rw [h,pow_succ]; ring

theorem square_high_registers (s : MachineState) (i : ℕ) (hi : 12 ≤ i) :
    (squareState s).registers i = s.registers i := by
  simp only [squareState,Function.update_apply]
  split_ifs <;> first | omega | rfl

theorem multiply_high_registers (s : MachineState) (i : ℕ) (hi : 12 ≤ i) :
    (multiplyState s).registers i = s.registers i := by
  simp only [multiplyState,Function.update_apply]
  split_ifs <;> first | omega | rfl

theorem step_high_registers (s : MachineState) (remaining i : ℕ) (hi : 12 ≤ i) :
    (lowPower s remaining).registers i = s.registers i ∧
      (highPower s remaining).registers i = s.registers i := by
  constructor
  · simp only [lowPower,Function.update_of_ne (by omega : i ≠ 1)]
    rw [square_high_registers _ i hi]
    simp [Function.update_of_ne (by omega : i ≠ 3)]
  · simp only [highPower,Function.update_of_ne (by omega : i ≠ 1)]
    rw [multiply_high_registers _ i hi]
    simp only [Function.update_of_ne (by omega : i ≠ 0)]
    rw [square_high_registers _ i hi]
    simp [Function.update_of_ne (by omega : i ≠ 3)]

theorem lowPower_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : PowerInv q initial (remaining+1) s) (hLow : s.registers 0 < s.registers 1/2) :
    PowerInv q initial remaining (lowPower s remaining) := by
  have hw := half_width remaining s h.width
  have hReconstruction : (q:ℝ) = (s.indices 1:ℝ)*(2:ℝ)^(remaining+1)+s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hNumeric := msb_low_step (q:ℝ) (s.registers 0) (s.indices 1) remaining
    hReconstruction h.lower (by simpa only [hw] using hLow)
  refine {
    zero := ?_
    one := ?_
    two := ?_
    realTwo := ?_
    metadata := ?_
    highRegisters := ?_
    memoryFrame := h.memoryFrame
    baseRe := ?_
    baseIm := ?_
    fuel := ?_
    width := ?_
    reconstruction := ?_
    lower := ?_
    upper := ?_
    accumulator := ?_
  }
  · simpa [lowPower,squareState] using h.zero
  · simpa [lowPower,squareState] using h.one
  · simpa [lowPower,squareState] using h.two
  · simpa [lowPower,squareState] using h.realTwo
  · intro i hi
    simp only [lowPower,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1)]
    exact h.metadata i hi
  · intro i hi
    exact ((step_high_registers s remaining i hi).1).trans (h.highRegisters i hi)
  · simpa [lowPower,squareState] using h.baseRe
  · simpa [lowPower,squareState] using h.baseIm
  · simp [lowPower]
  · simp [lowPower,hw]
  · simpa [lowPower,squareState,hw] using hNumeric.1
  · simpa [lowPower,squareState] using hNumeric.2.1
  · simpa [lowPower,squareState] using hNumeric.2.2
  · calc
      _ = accumulatorValue s^2 := lowPower_accumulator s remaining
      _ = (inputValue initial^s.indices 1)^2 := by rw [h.accumulator]
      _ = inputValue initial^(2*s.indices 1) := by rw [←pow_mul,Nat.mul_comm]
      _ = _ := by simp [lowPower]

theorem highPower_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : PowerInv q initial (remaining+1) s) (hHigh : ¬s.registers 0 < s.registers 1/2) :
    PowerInv q initial remaining (highPower s remaining) := by
  have hw := half_width remaining s h.width
  have hReconstruction : (q:ℝ) = (s.indices 1:ℝ)*(2:ℝ)^(remaining+1)+s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hNumeric := msb_high_step (q:ℝ) (s.registers 0) (s.indices 1) remaining
    hReconstruction h.upper (by simpa only [hw] using le_of_not_gt hHigh)
  refine {
    zero := ?_
    one := ?_
    two := ?_
    realTwo := ?_
    metadata := ?_
    highRegisters := ?_
    memoryFrame := h.memoryFrame
    baseRe := ?_
    baseIm := ?_
    fuel := ?_
    width := ?_
    reconstruction := ?_
    lower := ?_
    upper := ?_
    accumulator := ?_
  }
  · simpa [highPower,multiplyState,squareState] using h.zero
  · simpa [highPower,multiplyState,squareState] using h.one
  · simpa [highPower,multiplyState,squareState] using h.two
  · simpa [highPower,multiplyState,squareState] using h.realTwo
  · intro i hi
    simp only [highPower,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1)]
    exact h.metadata i hi
  · intro i hi
    exact ((step_high_registers s remaining i hi).2).trans (h.highRegisters i hi)
  · simpa [highPower,multiplyState,squareState] using h.baseRe
  · simpa [highPower,multiplyState,squareState] using h.baseIm
  · simp [highPower]
  · simp [highPower,hw]
  · simpa [highPower,multiplyState,squareState,hw] using hNumeric.1
  · simpa [highPower,multiplyState,squareState,hw] using hNumeric.2.1
  · simpa [highPower,multiplyState,squareState,hw] using hNumeric.2.2
  · have hInput : inputValue s = inputValue initial := by
      apply Complex.ext <;> simp [inputValue,h.baseRe,h.baseIm]
    calc
      _ = accumulatorValue s^2*inputValue s := highPower_accumulator s remaining
      _ = (inputValue initial^s.indices 1)^2*inputValue initial := by rw [h.accumulator,hInput]
      _ = inputValue initial^(2*s.indices 1)*inputValue initial := by rw [←pow_mul,Nat.mul_comm]
      _ = inputValue initial^(2*s.indices 1+1) := (pow_succ _ _).symm
      _ = _ := by simp [highPower]

theorem powerInv_set_pc (q remaining : ℕ) (initial s : MachineState) (pc : ℕ)
    (h : PowerInv q initial remaining s) : PowerInv q initial remaining {s with pc := pc} := by
  exact {
    zero := h.zero
    one := h.one
    two := h.two
    realTwo := h.realTwo
    metadata := h.metadata
    highRegisters := h.highRegisters
    memoryFrame := h.memoryFrame
    baseRe := h.baseRe
    baseIm := h.baseIm
    fuel := h.fuel
    width := h.width
    reconstruction := h.reconstruction
    lower := h.lower
    upper := h.upper
    accumulator := h.accumulator
  }

theorem power_bits_loop (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState)
    (hpc : s.pc = 12) (h : PowerInv q initial remaining s) :
    ∃ steps final, execute powerProgram steps s = some final ∧ final.pc = 31 ∧
      PowerInv q initial 0 final ∧ steps ≤ 19*remaining+1 := by
  induction remaining generalizing s with
  | zero =>
    let final : MachineState := {s with pc := 31}
    refine ⟨1,final,?_,rfl,powerInv_set_pc q 0 initial s 31 h,by omega⟩
    simp [execute,step,powerProgram,hpc,h.zero,h.fuel,final]
  | succ remaining ih =>
    by_cases hLow : s.registers 0 < s.registers 1/2
    · have hStep := lowPower_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      have hInv := lowPower_invariant q remaining initial s h hLow
      obtain ⟨t,final,hTail,hPc,hFinal,hCost⟩ := ih (lowPower s remaining) rfl hInv
      refine ⟨11+t,final,?_,hPc,hFinal,by omega⟩
      rw [execute_add,hStep,Option.bind_some]
      exact hTail
    · have hStep := highPower_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      have hInv := highPower_invariant q remaining initial s h hLow
      obtain ⟨t,final,hTail,hPc,hFinal,hCost⟩ := ih (highPower s remaining) rfl hInv
      refine ⟨19+t,final,?_,hPc,hFinal,by omega⟩
      rw [execute_add,hStep,Option.bind_some]
      exact hTail

theorem powerInv_zero_values (q : ℕ) (initial s : MachineState) (h : PowerInv q initial 0 s) :
    s.indices 1 = q ∧ s.registers 0 = 0 ∧ s.registers 1 = 1 ∧ s.indices 0 = 0 := by
  have hw : s.registers 1 = 1 := by simpa using h.width
  have hu : s.registers 0 < 1 := by simpa using h.upper
  have heq := h.reconstruction
  rw [hw,mul_one] at heq
  have hpR : (s.indices 1:ℝ) ≤ (q:ℝ) := by linarith [h.lower]
  have hqR : (q:ℝ) < (s.indices 1:ℝ)+1 := by linarith
  have hp : s.indices 1 ≤ q := by exact_mod_cast hpR
  have hq : q < s.indices 1+1 := by exact_mod_cast hqR
  have hn : s.indices 1 = q := by omega
  have hx : s.registers 0 = 0 := by rw [hn] at heq; linarith
  exact ⟨hn,hx,hw,h.fuel⟩

theorem powerProgram_correct (q : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hInput : initial.registers 0 = (q:ℝ)) :
    ∃ steps final, execute powerProgram steps initial = some final ∧ Halted powerProgram final ∧
      final.pc = 31 ∧ steps ≤ 22*Nat.clog 2 (q+1)+11 ∧
      accumulatorValue final = inputValue initial^q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      final.registers 5 = initial.registers 5 ∧ final.registers 7 = initial.registers 7 ∧
      (∀ i, 12 ≤ i → final.registers i = initial.registers i) := by
  let K := Nat.clog 2 (q+1)
  have hSetup := width_setup_execute initial hpc
  have hStart := widthReady_invariant q initial hInput
  obtain ⟨wide,hWide,hWidePc,hWideInv⟩ := width_loop q initial K 0 (widthReady initial) (by omega) rfl hStart
  have hReady := powerReady_execute wide hWidePc
  have hInv := powerReady_invariant q initial wide hWideInv
  obtain ⟨ticks,final,hBits,hPc,hFinal,hCost⟩ := power_bits_loop q initial K (powerReady wide) rfl hInv
  obtain ⟨hNat,hResidual,hWidth,hFuel⟩ := powerInv_zero_values q initial final hFinal
  have e0 := NLAScalarTrialSelector.execute_trans _ 7 (3*K+1) initial _ wide hSetup hWide
  have e1 := NLAScalarTrialSelector.execute_trans _ (7+(3*K+1)) 2 initial wide _ e0 hReady
  have e2 := NLAScalarTrialSelector.execute_trans _ (7+(3*K+1)+2) ticks initial _ final e1 hBits
  refine ⟨_,final,e2,?_,hPc,by dsimp [K] at *; omega,?_,hNat,hFuel,hResidual,hWidth,
    hFinal.memoryFrame,hFinal.metadata,hFinal.baseRe,hFinal.baseIm,hFinal.highRegisters⟩
  · simp [Halted,powerProgram,hPc]
  · simpa only [hNat] using hFinal.accumulator

theorem powerProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hInput : initial.registers 0 = (q:ℝ)) :
    ∃ steps final, execute (embedProgram before powerProgram after stop) steps initial = some final ∧
      (embedProgram before powerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+31 ∧ steps ≤ 22*Nat.clog 2 (q+1)+11 ∧
      accumulatorValue final = inputValue initial^q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      final.registers 5 = initial.registers 5 ∧ final.registers 7 = initial.registers 7 ∧
      (∀ i, 12 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCost,hPower,hNat,hFuel,hResidual,hWidth,hMem,hMeta,hRe,hIm,hReg⟩ :=
    powerProgram_correct q {initial with pc := 0} rfl hInput
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before powerProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before powerProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCost,hPower,hNat,hFuel,hResidual,hWidth,hMem,hMeta,hRe,hIm,hReg⟩

def exponentPrefix : Program := [.indexToReal 0 1120 1]
def naturalPowerProgram : Program := embedProgram exponentPrefix powerProgram [] .halt
def convertedExponent (s : MachineState) : MachineState :=
  {s with pc := 1,registers := Function.update s.registers 0 (s.indices 1120:ℝ)}

theorem naturalPowerProgram_length : naturalPowerProgram.length = 33 := by
  simp [naturalPowerProgram,embedProgram,exponentPrefix,powerProgram_length]

theorem convertedExponent_execute (s : MachineState) (hpc : s.pc = 0) :
    execute naturalPowerProgram 1 s = some (convertedExponent s) := by
  simp [execute,step,naturalPowerProgram,embedProgram,exponentPrefix,convertedExponent,hpc]

theorem naturalPowerProgram_correct (q : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hIndex : initial.indices 1120 = q) :
    ∃ steps final, execute naturalPowerProgram steps initial = some final ∧ Halted naturalPowerProgram final ∧
      final.pc = 32 ∧ steps ≤ 22*Nat.clog 2 (q+1)+12 ∧
      accumulatorValue final = inputValue initial^q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      final.registers 5 = initial.registers 5 ∧ final.registers 7 = initial.registers 7 ∧
      (∀ i, 12 ≤ i → final.registers i = initial.registers i) := by
  have hConvert := convertedExponent_execute initial hpc
  obtain ⟨ticks,final,hRun,hStop,hPc,hCost,hPower,hNat,hFuel,hResidual,hWidth,hMem,hMeta,hRe,hIm,hReg⟩ :=
    powerProgram_in_caller exponentPrefix [] .halt q (convertedExponent initial)
      (by simp [convertedExponent,exponentPrefix]) (by simp [convertedExponent,hIndex])
  change execute naturalPowerProgram ticks (convertedExponent initial) = some final at hRun
  change Halted naturalPowerProgram final at hStop
  have hAll := NLAScalarTrialSelector.execute_trans _ 1 ticks initial _ final hConvert hRun
  refine ⟨1+ticks,final,hAll,hStop,?_,by omega,?_,hNat,hFuel,hResidual,hWidth,hMem,hMeta,?_,?_,?_⟩
  · simpa [exponentPrefix] using hPc
  · simpa [inputValue,convertedExponent] using hPower
  · simpa [convertedExponent] using hRe
  · simpa [convertedExponent] using hIm
  · intro i hi
    exact (hReg i hi).trans (by simp [convertedExponent,Function.update_of_ne (by omega : i ≠ 0)])

theorem naturalPowerProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hIndex : initial.indices 1120 = q) :
    ∃ steps final, execute (embedProgram before naturalPowerProgram after stop) steps initial = some final ∧
      (embedProgram before naturalPowerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+32 ∧ steps ≤ 22*Nat.clog 2 (q+1)+12 ∧
      accumulatorValue final = inputValue initial^q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      final.registers 5 = initial.registers 5 ∧ final.registers 7 = initial.registers 7 ∧
      (∀ i, 12 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCost,hPower,hNat,hFuel,hResidual,hWidth,hMem,hMeta,hRe,hIm,hReg⟩ :=
    naturalPowerProgram_correct q {initial with pc := 0} rfl hIndex
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before naturalPowerProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before naturalPowerProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCost,hPower,hNat,hFuel,hResidual,hWidth,hMem,hMeta,hRe,hIm,hReg⟩

end NLAComplexIntegerPower

end
