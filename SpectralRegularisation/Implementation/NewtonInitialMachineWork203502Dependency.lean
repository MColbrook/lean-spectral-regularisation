module

public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.NewtonReciprocalWork

@[expose] public section

/-! Actual scalar reciprocal initialization from the ordinary constant
coefficient words, with guarded real divisions and a fully charged trace. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLANewtonInitialMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexPolynomialScale Polynomial
open NLANewtonReciprocal

def setupProgram : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 5 25 2 2,
  .read 8 5 3,
  .indexLiteral 3 1 4,
  .indexAdd 5 5 3 5,
  .read 9 5 6,
  .indexAdd 5 26 2 7,
  .literal 0 1 8,
  .write 5 0 9,
  .indexAdd 5 5 3 10,
  .literal 0 0 11,
  .write 5 0 12,
  .indexAdd 15 26 2 13,
  .indexLiteral 16 1 14]

def initialProgram : Program := setupProgram ++ scaleProgram.map (relocateInstruction 14 .halt)

theorem setupProgram_length : setupProgram.length = 14 := by decide

theorem initialProgram_length : initialProgram.length = 39 := by decide

theorem program_as_scaling : initialProgram = embedProgram setupProgram scaleProgram [] .halt := by decide

def setupState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 5 (s.indices 25)
  let ix := Function.update ix 3 1
  let ix := Function.update ix 5 (s.indices 25 + 1)
  let ix := Function.update ix 5 (s.indices 26)
  let ix := Function.update ix 5 (s.indices 26 + 1)
  let ix := Function.update ix 15 (s.indices 26)
  let ix := Function.update ix 16 1
  let re := Function.update s.registers 8 (s.memory (s.indices 25))
  let re := Function.update re 9 (s.memory (s.indices 25 + 1))
  let re := Function.update re 0 0
  let mem := Function.update s.memory (s.indices 26) 1
  {s with
    pc := 14
    indices := ix
    registers := re
    memory := Function.update mem (s.indices 26 + 1) 0}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute initialProgram 14 s = some (setupState s) := by
  simp [execute, step, initialProgram, setupProgram, hpc, setupState, Function.update_idem]

theorem setup_scalar (s : MachineState) (fb : ℕ) (c : ℂ) (hF : s.indices 25 = fb)
    (hWord : readComplex s.memory fb 0 = c) : leadingValue (setupState s) = c := by
  apply Complex.ext
  · simpa [leadingValue, setupState, hF, readComplex] using congrArg Complex.re hWord
  · simpa [leadingValue, setupState, hF, readComplex] using congrArg Complex.im hWord

theorem setup_one (s : MachineState) (gb : ℕ) (hG : s.indices 26 = gb) :
    readComplex (setupState s).memory gb 0 = 1 := by
  apply Complex.ext <;> simp [readComplex, setupState, hG]

theorem setup_memory (s : MachineState) (gb addr : ℕ) (hG : s.indices 26 = gb)
    (hAddr : addr < gb ∨ gb + 2 ≤ addr) : (setupState s).memory addr = s.memory addr := by
  have h0 : addr ≠ gb := by rcases hAddr with h | h <;> omega
  have h1 : addr ≠ gb + 1 := by rcases hAddr with h | h <;> omega
  simp [setupState, hG, Function.update_of_ne h0, Function.update_of_ne h1]

theorem setup_frames (s : MachineState) :
    (∀ i, 17 ≤ i → (setupState s).indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → (setupState s).registers i = s.registers i) := by
  constructor
  · intro i hi
    simp [setupState, Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 5), Function.update_of_ne (by omega : i ≠ 15),
      Function.update_of_ne (by omega : i ≠ 16)]
  · intro i hi
    simp [setupState, Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 8),
      Function.update_of_ne (by omega : i ≠ 9)]

structure InitialOutput (gb : ℕ) (c : ℂ) (initial final : MachineState) : Prop where
  base : final.indices 15 = gb
  count : final.indices 16 = 1
  value : readComplex final.memory gb 0 = c⁻¹
  scalar : leadingValue final = c
  memory : ∀ addr, addr < gb ∨ gb + 2 ≤ addr → final.memory addr = initial.memory addr
  indices : ∀ i, 17 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 10 ≤ i → final.registers i = initial.registers i

/-- Loads both ordinary constant-coefficient words before any output write,
materializes one, then executes both guarded real divisions for its complex
reciprocal. The nonzero promise is on the actual loaded word, not an inverse. -/
theorem initialProgram_correct (fb gb : ℕ) (c : ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hF : initial.indices 25 = fb) (hG : initial.indices 26 = gb)
    (hc : c ≠ 0) (hWord : readComplex initial.memory fb 0 = c) :
    ∃ final, execute initialProgram 39 initial = some final ∧ Halted initialProgram final ∧
      final.pc = 38 ∧ InitialOutput gb c initial final := by
  have hSetup := setup_execute initial hpc
  have hInput := setup_scalar initial fb c hF hWord
  have hWords : ∀ i < 1, readComplex (setupState initial).memory gb i = (1 : Polynomial ℂ).coeff i := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa only [coeff_one_zero] using setup_one initial gb hG
  have hDegree : (1 : Polynomial ℂ).degree < (1 : WithBot ℕ) := by
    simpa only [degree_one] using (show (0 : WithBot ℕ) < 1 by exact_mod_cast Nat.zero_lt_one)
  obtain ⟨final, hScale, hStop, hPc, hCount, _hPointer, _hCounter, hLeading,
      hCoefficients, _hSupport, _hRecovery, hMemory, hIndices, hRegisters, _hN, _hD⟩ :=
    scaleProgram_in_caller setupProgram [] .halt 1 gb 1 c (setupState initial)
      (by simp [setupState, setupProgram_length]) (by simp [setupState, hG])
      (by simp [setupState]) hInput (Or.inr hc) hDegree hWords
  rw [← program_as_scaling] at hScale hStop
  have hRun : execute initialProgram 39 initial = some final :=
    NLAScalarTrialSelector.execute_trans _ 14 25 initial (setupState initial) final hSetup hScale
  refine ⟨final, hRun, hStop, by simpa [setupProgram_length] using hPc, ?_⟩
  constructor
  · simpa [setupState, hG] using hIndices 15 (by decide)
  · exact hCount
  · simpa only [scaledPolynomial, mul_one, coeff_C_zero] using hCoefficients 0 (by decide)
  · exact hLeading
  · intro addr hAddr
    exact (hMemory addr (by simpa using hAddr)).trans (setup_memory initial gb addr hG hAddr)
  · intro i hi
    exact (hIndices i (by omega)).trans ((setup_frames initial).1 i hi)
  · intro i hi
    exact (hRegisters i (by omega)).trans ((setup_frames initial).2 i hi)

theorem initialProgram_in_caller (before after : Program) (stop : Instruction)
    (fb gb : ℕ) (c : ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hF : initial.indices 25 = fb) (hG : initial.indices 26 = gb)
    (hc : c ≠ 0) (hWord : readComplex initial.memory fb 0 = c) :
    ∃ final, execute (embedProgram before initialProgram after stop) 39 initial = some final ∧
      (embedProgram before initialProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 38 ∧ InitialOutput gb c initial final := by
  obtain ⟨final, hRun, hHalt, hPc, hOut⟩ :=
    initialProgram_correct fb gb c {initial with pc := 0} rfl hF hG hc hWord
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before initialProgram after stop 39 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨relocateState before.length final, hAll,
    embedProgram_halt_target before initialProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, ?_⟩
  exact ⟨hOut.base, hOut.count, hOut.value, hOut.scalar, hOut.memory, hOut.indices, hOut.registers⟩

theorem initialOutput_newton_value {gb : ℕ} {f : Polynomial ℂ} {initial final : MachineState}
    (h : InitialOutput gb (f.coeff 0) initial final) :
    readComplex final.memory gb 0 = (inverseApprox f 0).coeff 0 := by
  simpa only [inverseApprox, coeff_C_zero] using h.value

theorem initialOutput_newton_coefficients {gb : ℕ} {f : Polynomial ℂ} {initial final : MachineState}
    (h : InitialOutput gb (f.coeff 0) initial final) :
    ∀ i < 1, readComplex final.memory gb i = (inverseApprox f 0).coeff i := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  exact initialOutput_newton_value h

/-- For actual reversed monic divisor words, the division guard is derived
from monicity; there is no supplied scalar or inverse-coefficient witness. -/
theorem initialProgram_monic_reverse (fb gb : ℕ) (g : Polynomial ℂ) (hg : g.Monic)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hF : initial.indices 25 = fb) (hG : initial.indices 26 = gb)
    (hWord : readComplex initial.memory fb 0 = g.reverse.coeff 0) :
    ∃ final, execute initialProgram 39 initial = some final ∧ Halted initialProgram final ∧
      final.pc = 38 ∧ InitialOutput gb 1 initial final := by
  apply initialProgram_correct fb gb 1 initial hpc hF hG one_ne_zero
  exact hWord.trans (monic_reverse_constant g hg)

end NLANewtonInitialMachine

end
