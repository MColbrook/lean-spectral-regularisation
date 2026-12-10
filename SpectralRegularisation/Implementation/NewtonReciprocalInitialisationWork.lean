module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.NewtonInitialMachineWork203502Dependency

@[expose] public section

/-! Actual ordinary-memory initialization for a truncated reciprocal.
Capacity is still supplied at this layer; no initialized reciprocal table,
coefficient inverse, or zeroed workspace is an input. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonReciprocalInitialisation

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLAPolynomialPadCopy NLANewtonInitialMachine Polynomial

def setupCode : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 1030 1026 2 2,
  .indexAdd 3 1024 1024 3,
  .indexAdd 1031 1030 3 4,
  .indexAdd 1032 1031 3 5,
  .indexAdd 0 1024 2 6,
  .indexAdd 1 1041 2 7,
  .indexAdd 16 1040 2 8,
  .indexAdd 17 1030 2 9]

def scalarBridge : Program := [.indexAdd 25 1030 2 51, .indexAdd 26 1032 2 52]
def copyBridge : Program := [
  .indexAdd 0 1024 2 92, .indexLiteral 1 1 93,
  .indexAdd 16 1032 2 94, .indexAdd 17 1031 2 95]

def beforeCopy : Program := setupCode ++
  padCopyProgram.map (relocateInstruction 9 (.indexLiteral 2 0 50)) ++ scalarBridge ++
  initialProgram.map (relocateInstruction 52 (.indexLiteral 2 0 91)) ++ copyBridge

def initialiseProgram : Program := embedProgram beforeCopy padCopyProgram [.halt] (.indexLiteral 1025 1 136)

def afterFirstCopy : Program := scalarBridge ++
  initialProgram.map (relocateInstruction 52 (.indexLiteral 2 0 91)) ++ copyBridge ++
  padCopyProgram.map (relocateInstruction 95 (.indexLiteral 1025 1 136)) ++ [.halt]

def beforeScalar : Program := setupCode ++
  padCopyProgram.map (relocateInstruction 9 (.indexLiteral 2 0 50)) ++ scalarBridge

def afterScalar : Program := copyBridge ++
  padCopyProgram.map (relocateInstruction 95 (.indexLiteral 1025 1 136)) ++ [.halt]

theorem setupCode_length : setupCode.length = 9 := by decide
theorem beforeScalar_length : beforeScalar.length = 52 := by decide
theorem beforeCopy_length : beforeCopy.length = 95 := by decide
theorem initialiseProgram_length : initialiseProgram.length = 137 := by decide

theorem program_as_firstCopy : initialiseProgram =
    embedProgram setupCode padCopyProgram afterFirstCopy (.indexLiteral 2 0 50) := by decide

theorem program_as_scalar : initialiseProgram =
    embedProgram beforeScalar initialProgram afterScalar (.indexLiteral 2 0 91) := by decide

def preparedState (s : MachineState) : MachineState :=
  let P := s.indices 1024
  let wb := s.indices 1026
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1030 wb
  let ix := Function.update ix 3 (P+P)
  let ix := Function.update ix 1031 (wb+(P+P))
  let ix := Function.update ix 1032 (wb+(P+P)+(P+P))
  let ix := Function.update ix 0 P
  let ix := Function.update ix 1 (s.indices 1041)
  let ix := Function.update ix 16 (s.indices 1040)
  {s with pc := 9, indices := Function.update ix 17 wb}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute initialiseProgram 9 s = some (preparedState s) := by
  simp [execute, step, initialiseProgram, embedProgram, beforeCopy, setupCode, hpc, preparedState]

def scalarReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 25 (s.indices 1030)
  {s with pc := 52, indices := Function.update ix 26 (s.indices 1032)}

theorem scalar_bridge_execute (s : MachineState) (hpc : s.pc = 49) :
    execute initialiseProgram 3 s = some (scalarReady s) := by
  simp [execute, step, initialiseProgram, embedProgram, beforeCopy, setupCode, scalarBridge,
    copyBridge, padCopyProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram, initialProgram, setupProgram,
    NLAComplexPolynomialScale.scaleProgram, relocateInstruction, hpc, scalarReady]

def copyReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1024)
  let ix := Function.update ix 1 1
  let ix := Function.update ix 16 (s.indices 1032)
  {s with pc := 95, indices := Function.update ix 17 (s.indices 1031)}

theorem copy_bridge_execute (s : MachineState) (hpc : s.pc = 90) :
    execute initialiseProgram 5 s = some (copyReady s) := by
  simp [execute, step, initialiseProgram, embedProgram, beforeCopy, setupCode, scalarBridge,
    copyBridge, padCopyProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram, initialProgram, setupProgram,
    NLAComplexPolynomialScale.scaleProgram, relocateInstruction, hpc, copyReady]

def finishedState (s : MachineState) : MachineState :=
  {s with pc := 136, indices := Function.update s.indices 1025 1}

theorem finish_execute (s : MachineState) (hpc : s.pc = 135) :
    execute initialiseProgram 1 s = some (finishedState s) := by
  simp [execute, step, initialiseProgram, embedProgram, beforeCopy, setupCode, scalarBridge,
    copyBridge, padCopyProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram, initialProgram, setupProgram,
    NLAComplexPolynomialScale.scaleProgram, relocateInstruction, hpc, finishedState]

theorem finished_halted (s : MachineState) : Halted initialiseProgram (finishedState s) := by
  simp [Halted, initialiseProgram, embedProgram, beforeCopy, setupCode, scalarBridge,
    copyBridge, padCopyProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram, initialProgram, setupProgram,
    NLAComplexPolynomialScale.scaleProgram, relocateInstruction, finishedState]

theorem prefix_frame {memory memory' : ℕ → ℝ} (count source out span : ℕ)
    (hSep : source+2*count ≤ out ∨ out+span ≤ source)
    (hMem : ∀ addr, addr < out ∨ out+span ≤ addr → memory' addr = memory addr) :
    ∀ i < count, readComplex memory' source i = readComplex memory source i := by
  intro i hi
  apply readComplex_congr
  · apply hMem; rcases hSep with h | h <;> omega
  · apply hMem; rcases hSep with h | h <;> omega

theorem setup_indices (s : MachineState) (i : ℕ) (hi : 1035 ≤ i) :
    (preparedState s).indices i = s.indices i := by
  simp [preparedState, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1032),
    Function.update_of_ne (by omega : i ≠ 1031), Function.update_of_ne (by omega : i ≠ 3),
    Function.update_of_ne (by omega : i ≠ 1030), Function.update_of_ne (by omega : i ≠ 2)]

theorem scalarReady_indices (s : MachineState) (i : ℕ) (hi : 1035 ≤ i) :
    (scalarReady s).indices i = s.indices i := by
  simp [scalarReady, Function.update_of_ne (by omega : i ≠ 26),
    Function.update_of_ne (by omega : i ≠ 25), Function.update_of_ne (by omega : i ≠ 2)]

theorem copyReady_indices (s : MachineState) (i : ℕ) (hi : 1035 ≤ i) :
    (copyReady s).indices i = s.indices i := by
  simp [copyReady, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

/-- Computes the starting inverse from actual coefficient words and clears
every padded tail. The nonzero guard is on the actual constant coefficient. -/
theorem initialiseProgram_correct (P M source wb : ℕ) (hPpos : 0 < P) (hMP : M ≤ P)
    (hSep : source+2*M ≤ wb ∨ wb+6*P ≤ source)
    (f : Polynomial ℂ) (hf : f.degree < (M : WithBot ℕ)) (hf0 : f.coeff 0 ≠ 0)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hM : initial.indices 1041 = M) (hS : initial.indices 1040 = source)
    (hWords : ∀ i < M, readComplex initial.memory source i = f.coeff i) :
    ∃ steps final, execute initialiseProgram steps initial = some final ∧
      Halted initialiseProgram final ∧ final.pc = 136 ∧
      final.indices 1024 = P ∧ final.indices 1025 = 1 ∧ final.indices 1026 = wb ∧
      (∀ i < P, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (inverseApprox f 0).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+6*P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 38*P+111 := by
  have hSetup := setup_execute initial hpc
  have hPadSep : M = 0 ∨ wb+2*P ≤ source ∨ source+2*M ≤ wb := by
    rcases hSep with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (by omega))
  obtain ⟨t1, s1, ex1, stop1, pc1, out1, cost1⟩ :=
    padCopyProgram_in_caller setupCode afterFirstCopy (.indexLiteral 2 0 50)
      P M source wb f hMP hPadSep (preparedState initial)
      (by simp [preparedState, setupCode_length])
      (by simp [preparedState, hP]) (by simp [preparedState, hM])
      (by simp [preparedState, hS]) (by simp [preparedState, hW]) hWords
  rw [← program_as_firstCopy] at ex1 stop1
  have hs1pc : s1.pc = 49 := by simpa [setupCode_length] using pc1
  have hs1 (i : ℕ) (hi : 34 ≤ i) := out1.indices i hi
  have hF1 : ∀ i < P, readComplex s1.memory wb i = f.coeff i := by
    simpa only [truncate_eq_self M f hf] using out1.coefficients
  have hScalar := scalar_bridge_execute s1 hs1pc
  have hFB : (scalarReady s1).indices 25 = wb := by
    simpa [scalarReady, preparedState, hW] using hs1 1030 (by decide)
  have hHB : (scalarReady s1).indices 26 = wb+4*P := by
    have h := hs1 1032 (by decide)
    simp [preparedState, hW, hP] at h
    simp [scalarReady, h]
    omega
  obtain ⟨ss, exs, stops, pcs, outs⟩ := initialProgram_in_caller beforeScalar afterScalar
    (.indexLiteral 2 0 91) wb (wb+4*P) (f.coeff 0) (scalarReady s1)
      (by simp [scalarReady, beforeScalar_length]) hFB hHB hf0 (hF1 0 hPpos)
  rw [← program_as_scalar] at exs stops
  have hsspc : ss.pc = 90 := by simpa [beforeScalar_length] using pcs
  have hCopy := copy_bridge_execute ss hsspc
  have hss (i : ℕ) (hi : 34 ≤ i) : ss.indices i = (preparedState initial).indices i := by
    have h26 : i ≠ 26 := by omega
    have h25 : i ≠ 25 := by omega
    have h2 : i ≠ 2 := by omega
    have he : (scalarReady s1).indices i = s1.indices i := by
      simp [scalarReady, Function.update_of_ne h26, Function.update_of_ne h25, Function.update_of_ne h2]
    exact (outs.indices i (by omega)).trans (he.trans (hs1 i hi))
  obtain ⟨t2, s2, ex2, stop2, pc2, out2, cost2⟩ :=
    padCopyProgram_in_caller beforeCopy [.halt] (.indexLiteral 1025 1 136)
      P 1 (wb+4*P) (wb+2*P) (C (f.coeff 0)⁻¹) (by omega)
      (Or.inr (Or.inl (by omega))) (copyReady ss)
      (by simp [copyReady, beforeCopy_length])
      (by simpa [copyReady, preparedState, hP] using hss 1024 (by decide))
      (by simp [copyReady])
      (by have h := hss 1032 (by decide); simp [copyReady, preparedState, hW, hP] at h ⊢; omega)
      (by have h := hss 1031 (by decide); simp [copyReady, preparedState, hW, hP] at h ⊢; omega)
      (by
        intro i hi
        have hi0 : i = 0 := by omega
        subst i
        simpa only [copyReady, coeff_C_zero] using outs.value)
  change execute initialiseProgram t2 (copyReady ss) = some s2 at ex2
  have hs2pc : s2.pc = 135 := by simpa [beforeCopy_length] using pc2
  have hFinish := finish_execute s2 hs2pc
  have e0 := NLAScalarTrialSelector.execute_trans _ 9 t1 initial (preparedState initial) s1 hSetup ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (9+t1) 3 initial s1 (scalarReady s1) e0 hScalar
  have e2 := NLAScalarTrialSelector.execute_trans _ (9+t1+3) 39 initial _ ss e1 exs
  have e3 := NLAScalarTrialSelector.execute_trans _ (9+t1+3+39) 5 initial ss (copyReady ss) e2 hCopy
  have e4 := NLAScalarTrialSelector.execute_trans _ (9+t1+3+39+5) t2 initial _ s2 e3 ex2
  have e5 := NLAScalarTrialSelector.execute_trans _ (9+t1+3+39+5+t2) 1 initial s2 (finishedState s2) e4 hFinish
  have hFs : ∀ i < P, readComplex ss.memory wb i = f.coeff i := by
    intro i hi
    exact (prefix_frame P wb (wb+4*P) 2 (Or.inl (by omega)) outs.memory i hi).trans (hF1 i hi)
  have hF2 : ∀ i < P, readComplex s2.memory wb i = f.coeff i := by
    intro i hi
    exact (prefix_frame P wb (wb+2*P) (2*P) (Or.inl (by omega)) out2.memory i hi).trans (hFs i hi)
  refine ⟨9+t1+3+39+5+t2+1, finishedState s2, e5, finished_halted s2, rfl, ?_, by simp [finishedState],
    ?_, hF2, ?_, ?_, ?_, ?_, by omega⟩
  · have h := (out2.indices 1024 (by decide)).trans (by simpa [copyReady] using hss 1024 (by decide))
    simpa [finishedState, preparedState, hP] using h
  · have h := (out2.indices 1026 (by decide)).trans (by simpa [copyReady] using hss 1026 (by decide))
    simpa [finishedState, preparedState, hW] using h
  · intro i hi
    have hOne : (C (f.coeff 0)⁻¹ : Polynomial ℂ).degree < (1 : WithBot ℕ) :=
      degree_C_lt
    simpa only [finishedState, inverseApprox, truncate_eq_self 1 _ hOne] using out2.coefficients i hi
  · intro addr hAddr
    have a1 : addr < wb ∨ wb+2*P ≤ addr := by rcases hAddr with h | h <;> omega
    have as' : addr < wb+4*P ∨ wb+4*P+2 ≤ addr := by rcases hAddr with h | h <;> omega
    have a2 : addr < wb+2*P ∨ wb+2*P+2*P ≤ addr := by rcases hAddr with h | h <;> omega
    exact (out2.memory addr a2).trans ((outs.memory addr as').trans (out1.memory addr a1))
  · intro i hi
    have he : i ≠ 1025 := by omega
    change Function.update s2.indices 1025 1 i = initial.indices i
    rw [Function.update_of_ne he, out2.indices i (by omega), copyReady_indices ss i hi]
    exact (hss i (by omega)).trans (setup_indices initial i hi)
  · intro i hi
    exact (out2.registers i (by omega)).trans ((outs.registers i (by omega)).trans (out1.registers i (by omega)))

theorem initialiseProgram_in_caller (before after : Program) (stop : Instruction)
    (P M source wb : ℕ) (hPpos : 0 < P) (hMP : M ≤ P)
    (hSep : source+2*M ≤ wb ∨ wb+6*P ≤ source)
    (f : Polynomial ℂ) (hf : f.degree < (M : WithBot ℕ)) (hf0 : f.coeff 0 ≠ 0)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hM : initial.indices 1041 = M) (hS : initial.indices 1040 = source)
    (hWords : ∀ i < M, readComplex initial.memory source i = f.coeff i) :
    ∃ steps final, execute (embedProgram before initialiseProgram after stop) steps initial = some final ∧
      (embedProgram before initialiseProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+136 ∧
      final.indices 1024 = P ∧ final.indices 1025 = 1 ∧ final.indices 1026 = wb ∧
      (∀ i < P, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (inverseApprox f 0).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+6*P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 38*P+111 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCost⟩ :=
    initialiseProgram_correct P M source wb hPpos hMP hSep f hf hf0
      {initial with pc := 0} rfl hP hW hM hS hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before initialiseProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before initialiseProgram after stop final hHalt,
    congrArg (before.length+·) hPc, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCost⟩

end NLANewtonReciprocalInitialisation

end
