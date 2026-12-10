module

public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency

@[expose] public section

/-! Actual degree discovery followed by guarded in-place monic normalization.
Only ordinary padded coefficient words are input; zero is handled separately
by the computed effective count and executes no scalar division. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLAPolynomialNormalization

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

def degreeStop : Instruction := .indexLiteral 6 0 24

def degreePrefix : Program := degreeProgram.map (relocateInstruction 0 degreeStop)

def mappedScale : Program := NLAComplexPolynomialScale.scaleProgram.map (relocateInstruction 24 .halt)

def normalizationProgram : Program := degreePrefix ++ mappedScale

theorem degreePrefix_length : degreePrefix.length = 24 := by decide

theorem normalizationProgram_length : normalizationProgram.length = 49 := by decide

theorem program_as_degree : normalizationProgram =
    embedProgram [] degreeProgram mappedScale degreeStop := by decide

theorem program_as_scale : normalizationProgram =
    embedProgram degreePrefix NLAComplexPolynomialScale.scaleProgram [] .halt := by decide

def bridgeState (s : MachineState) : MachineState :=
  {s with pc := 24, indices := Function.update s.indices 6 0}

theorem bridge_execute (s : MachineState) (hpc : s.pc = 23) :
    execute normalizationProgram 1 s = some (bridgeState s) := by
  simp [execute, step, normalizationProgram, degreePrefix, mappedScale,
    degreeProgram, degreeStop, hpc, bridgeState, relocateInstruction]

structure NormalizationOutput (N base : ℕ) (p : Polynomial ℂ)
    (initial final : MachineState) : Prop where
  degree : final.indices 1 = p.natDegree
  count : final.indices 16 = if p = 0 then 0 else p.natDegree + 1
  count_le : final.indices 16 ≤ N
  leading : leadingValue final = p.leadingCoeff
  coefficients : ∀ i < final.indices 16,
    readComplex final.memory base i = (NLAComplexPolynomialScale.scaledPolynomial p p.leadingCoeff).coeff i
  support : (NLAComplexPolynomialScale.scaledPolynomial p p.leadingCoeff).degree <
    (final.indices 16 : WithBot ℕ)
  monic : p ≠ 0 → (NLAComplexPolynomialScale.scaledPolynomial p p.leadingCoeff).Monic
  recovery : C p.leadingCoeff * NLAComplexPolynomialScale.scaledPolynomial p p.leadingCoeff = p
  memory : ∀ addr, addr < base ∨ base + 2 * final.indices 16 ≤ addr →
    final.memory addr = initial.memory addr
  input_count : final.indices 0 = N
  indices : ∀ i, 7 ≤ i → i ≠ 16 → final.indices i = initial.indices i
  registers : ∀ i, 10 ≤ i → final.registers i = initial.registers i

theorem NormalizationOutput.zero_iff {N base : ℕ} {p : Polynomial ℂ}
    {initial final : MachineState} (h : NormalizationOutput N base p initial final) :
    final.indices 16 = 0 ↔ p = 0 := by
  rw [h.count]
  by_cases hp : p = 0 <;> simp [hp]

/-- A single fixed program computes the actual degree, leading coefficient,
zero flag and monic coefficient table from an ordinary padded input array.
Every scalar division is guarded; the zero array has no such transition. -/
theorem normalizationProgram_correct (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hN : initial.indices 0 = N) (hBase : initial.indices 15 = base)
    (hp : p.degree < (N : WithBot ℕ))
    (hWords : ∀ i < N, readComplex initial.memory base i = p.coeff i) :
    ∃ t final, execute normalizationProgram t initial = some final ∧ Halted normalizationProgram final ∧
      final.pc = 48 ∧ NormalizationOutput N base p initial final ∧ t ≤ 30 * N + 18 := by
  obtain ⟨td, found, hDegreeRun, _hFoundInstruction, hFoundPc, hDegree, hK, hNout, hDegreeCost⟩ :=
    degreeProgram_in_caller [] mappedScale degreeStop N base p initial (by simpa using hpc) hN hBase hp hWords
  rw [← program_as_degree] at hDegreeRun
  have hFoundPc' : found.pc = 23 := by simpa using hFoundPc
  let K := found.indices 16
  have hBridge := bridge_execute found hFoundPc'
  have hPrefix : execute normalizationProgram (td + 1) initial = some (bridgeState found) :=
    NLAScalarTrialSelector.execute_trans _ td 1 initial found _ hDegreeRun hBridge
  have hBridgeBase : (bridgeState found).indices 15 = base := by
    simpa [bridgeState] using (hDegree.indices 15 (by decide) (by decide)).trans hBase
  have hBridgeCount : (bridgeState found).indices 16 = K := by simp [bridgeState, K]
  have hBridgeWords : ∀ i < K, readComplex (bridgeState found).memory base i = p.coeff i := by
    intro i hi
    simpa [bridgeState, hDegree.memory] using hWords i (lt_of_lt_of_le hi hK)
  have hScalar : K = 0 ∨ p.leadingCoeff ≠ 0 := by
    simpa only [K, hDegree.leadingValue_eq] using hDegree.scalar_guard
  obtain ⟨final, hScaleRun, hStop, hFinalPc, hCount, _hPointer, _hCounter, hLeading,
      hOutput, hSupport, hRecovery, hMemory, hIndices, hRegisters, hNfinal, hDfinal⟩ :=
    NLAComplexPolynomialScale.scaleProgram_in_caller degreePrefix [] .halt K base p p.leadingCoeff
      (bridgeState found) (by simp [bridgeState, degreePrefix_length]) hBridgeBase hBridgeCount
      hDegree.leadingValue_eq hScalar hDegree.support hBridgeWords
  rw [← program_as_scale] at hScaleRun hStop
  have hRun := NLAScalarTrialSelector.execute_trans _ (td + 1) (18 * K + 7) initial
    (bridgeState found) final hPrefix hScaleRun
  have hFinalPc' : final.pc = 48 := by simpa [degreePrefix_length] using hFinalPc
  refine ⟨td + 1 + (18 * K + 7), final, hRun, ?_, hFinalPc', ?_, ?_⟩
  · exact hStop
  · constructor
    · simpa [bridgeState] using hDfinal.trans hDegree.degree
    · exact hCount.trans hDegree.count
    · exact hCount.le.trans hK
    · exact hLeading
    · simpa only [hCount] using hOutput
    · simpa only [hCount] using hSupport
    · exact NLAComplexPolynomialScale.scaledPolynomial_monic p
    · exact hRecovery
    · intro addr hAddr
      rw [hMemory addr (by simpa only [hCount] using hAddr)]
      exact congrFun hDegree.memory addr
    · simpa [bridgeState] using hNfinal.trans hNout
    · intro i hi hi16
      exact (hIndices i hi).trans (by
        simpa [bridgeState, Function.update_of_ne (by omega : i ≠ 6)] using
          hDegree.indices i (by omega) hi16)
    · intro i hi
      exact (hRegisters i (by omega)).trans (hDegree.registers i hi)
  · dsimp [K]
    omega

theorem normalizationProgram_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 0 = N) (hBase : initial.indices 15 = base)
    (hp : p.degree < (N : WithBot ℕ))
    (hWords : ∀ i < N, readComplex initial.memory base i = p.coeff i) :
    ∃ t final, execute (embedProgram before normalizationProgram after stop) t initial = some final ∧
      (embedProgram before normalizationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 48 ∧ NormalizationOutput N base p initial final ∧ t ≤ 30 * N + 18 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hOut, hCost⟩ :=
    normalizationProgram_correct N base p {initial with pc := 0} rfl hN hBase hp hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length + 0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before normalizationProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before normalizationProgram after stop final hHalt,
    congrArg (before.length + ·) hPc, ?_, hCost⟩
  exact ⟨hOut.degree, hOut.count, hOut.count_le, hOut.leading, hOut.coefficients,
    hOut.support, hOut.monic, hOut.recovery, hOut.memory, hOut.input_count, hOut.indices, hOut.registers⟩

end NLAPolynomialNormalization

end
