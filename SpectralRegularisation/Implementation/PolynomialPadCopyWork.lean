module

public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.NewtonReciprocalWork

@[expose] public section

/-! Actual zero-padding and padPrefix copying for ordinary polynomial arrays.
The program first zeros its entire output, then copies the supplied padPrefix.
It does not receive a padded coefficient table as an oracle. -/

noncomputable section

set_option maxRecDepth 8192

namespace NLAPolynomialPadCopy

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal Polynomial

def setup : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 30 1 2 2,
  .indexAdd 31 0 2 3,
  .indexAdd 32 16 2 4,
  .indexAdd 33 17 2 5,
  .indexAdd 0 0 0 6,
  .indexAdd 16 33 2 7]

def zeroBridge : Program := [
  .indexAdd 0 30 2 17,
  .indexAdd 16 32 2 18,
  .indexAdd 17 33 2 19,
  .indexLiteral 20 1 20]

def padPrefix : Program := setup ++
  NLAZeroWordArray.zeroProgram.map (relocateInstruction 7 (.indexLiteral 2 0 16)) ++ zeroBridge

def finish : Program := [.indexAdd 0 31 2 40, .halt]

def padCopyProgram : Program :=
  embedProgram padPrefix NLAToomStridedGather.gatherProgram finish (.indexLiteral 2 0 39)

theorem setup_length : setup.length = 7 := by decide
theorem prefix_length : padPrefix.length = 20 := by decide
theorem padCopyProgram_length : padCopyProgram.length = 41 := by decide

def zeroAfter : Program := zeroBridge ++
  NLAToomStridedGather.gatherProgram.map (relocateInstruction 20 (.indexLiteral 2 0 39)) ++ finish

theorem program_as_zero : padCopyProgram =
    embedProgram setup NLAZeroWordArray.zeroProgram zeroAfter (.indexLiteral 2 0 16) := by decide

def setupState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 30 (s.indices 1)
  let ix := Function.update ix 31 (s.indices 0)
  let ix := Function.update ix 32 (s.indices 16)
  let ix := Function.update ix 33 (s.indices 17)
  let ix := Function.update ix 0 (2 * s.indices 0)
  {s with pc := 7, indices := Function.update ix 16 (s.indices 17)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute padCopyProgram 7 s = some (setupState s) := by
  simp [execute, step, padCopyProgram, embedProgram, padPrefix, setup, hpc, setupState,
    relocateInstruction, Nat.two_mul]

def bridgeState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 30)
  let ix := Function.update ix 16 (s.indices 32)
  let ix := Function.update ix 17 (s.indices 33)
  {s with pc := 20, indices := Function.update ix 20 1}

theorem bridge_execute (s : MachineState) (hpc : s.pc = 15) :
    execute padCopyProgram 5 s = some (bridgeState s) := by
  simp [execute, step, padCopyProgram, embedProgram, padPrefix, setup, zeroBridge,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram,
    relocateInstruction, hpc, bridgeState]

def finalState (s : MachineState) : MachineState :=
  {s with
    pc := 40
    indices := Function.update (Function.update s.indices 2 0) 0 (s.indices 31)}

theorem finish_execute (s : MachineState) (hpc : s.pc = 38) :
    execute padCopyProgram 2 s = some (finalState s) := by
  simp [execute, step, padCopyProgram, embedProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram,
    relocateInstruction, hpc, finalState]

theorem finalState_halted (s : MachineState) : Halted padCopyProgram (finalState s) := by
  simp [Halted, padCopyProgram, embedProgram, padPrefix, setup, zeroBridge, finish,
    NLAZeroWordArray.zeroProgram, NLAToomStridedGather.gatherProgram,
    relocateInstruction, finalState]

theorem source_outside {P m source destination i : ℕ} (hi : i < m)
    (hSep : m = 0 ∨ destination + 2 * P ≤ source ∨ source + 2 * m ≤ destination) :
    (source + 2*i < destination ∨ destination + 2*P ≤ source + 2*i) ∧
      (source + 2*i+1 < destination ∨ destination + 2*P ≤ source + 2*i+1) := by
  rcases hSep with h | h | h <;> constructor <;> omega

structure PadCopyOutput (P m source destination : ℕ) (p : Polynomial ℂ)
    (initial final : MachineState) : Prop where
  coefficients : ∀ i < P, readComplex final.memory destination i = (truncate m p).coeff i
  sourceWords : ∀ i < m, readComplex final.memory source i = readComplex initial.memory source i
  memory : ∀ addr, addr < destination ∨ destination + 2*P ≤ addr →
    final.memory addr = initial.memory addr
  count : final.indices 0 = P
  sourceBase : final.indices 16 = source
  destinationBase : final.indices 17 = destination
  indices : ∀ i, 34 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 1 ≤ i → final.registers i = initial.registers i

theorem readComplex_congr {memory memory' : ℕ → ℝ} (base i : ℕ)
    (hRe : memory (base+2*i) = memory' (base+2*i))
    (hIm : memory (base+2*i+1) = memory' (base+2*i+1)) :
    readComplex memory base i = readComplex memory' base i := by
  apply Complex.ext <;> simp only [readComplex, Complex.re, Complex.im] <;> assumption

/-- A uniform actual instruction program, including both the output clearing
and the copy. No degree promise is required for the supplied prefix. -/
theorem padCopyProgram_correct (P m source destination : ℕ) (p : Polynomial ℂ)
    (hm : m ≤ P)
    (hSep : m = 0 ∨ destination+2*P ≤ source ∨ source+2*m ≤ destination)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 0 = P) (hM : initial.indices 1 = m)
    (hS : initial.indices 16 = source) (hD : initial.indices 17 = destination)
    (hWords : ∀ i < m, readComplex initial.memory source i = p.coeff i) :
    ∃ steps final, execute padCopyProgram steps initial = some final ∧
      Halted padCopyProgram final ∧ final.pc = 40 ∧
      PadCopyOutput P m source destination p initial final ∧ steps ≤ 19*P+27 := by
  have hSetup := setup_execute initial hpc
  obtain ⟨tz, z, hZrun, hZstop, hZpc, hZzero, hZmem, hZcount, hZI, hZR, hZcost⟩ :=
    NLAZeroWordArray.zeroProgram_in_caller setup zeroAfter (.indexLiteral 2 0 16)
      (2*P) destination (setupState initial)
      (by simp [setupState, setup_length])
      (by simp [setupState, hP]) (by simp [setupState, hD])
  rw [← program_as_zero] at hZrun hZstop
  have hzpc : z.pc = 15 := by simpa [setup_length] using hZpc
  have hBridge := bridge_execute z hzpc
  have hSaved (i : ℕ) (hi : 4 ≤ i) := hZI i hi
  have hb0 : (bridgeState z).indices 0 = m := by
    simpa [bridgeState, setupState, hM] using hSaved 30 (by decide)
  have hb16 : (bridgeState z).indices 16 = source := by
    simpa [bridgeState, setupState, hS] using hSaved 32 (by decide)
  have hb17 : (bridgeState z).indices 17 = destination := by
    simpa [bridgeState, setupState, hD] using hSaved 33 (by decide)
  have hGSep : destination+2*m ≤ source ∨ source+2*1*m ≤ destination := by
    rcases hSep with h | h | h
    · simpa [h] using le_total destination source
    · left; omega
    · right; simpa using h
  obtain ⟨tg, g, hGrun, hGstop, hGpc, hGwords, hGmem, hGcount, hGI, hGR, hGcost⟩ :=
    NLAToomStridedGather.gatherProgram_in_caller padPrefix finish (.indexLiteral 2 0 39)
      m source destination 1 (bridgeState z)
      (by simp [bridgeState, prefix_length]) hb0 hb16 hb17
      (by simp [bridgeState]) (by decide) hGSep
  change execute padCopyProgram tg (bridgeState z) = some g at hGrun
  have hgpc : g.pc = 38 := by simpa [prefix_length] using hGpc
  have hFinish := finish_execute g hgpc
  have hRun1 := NLAScalarTrialSelector.execute_trans _ 7 tz initial (setupState initial) z hSetup hZrun
  have hRun2 := NLAScalarTrialSelector.execute_trans _ (7+tz) 5 initial z (bridgeState z) hRun1 hBridge
  have hRun3 := NLAScalarTrialSelector.execute_trans _ (7+tz+5) tg initial (bridgeState z) g hRun2 hGrun
  have hRun := NLAScalarTrialSelector.execute_trans _ (7+tz+5+tg) 2 initial g (finalState g) hRun3 hFinish
  have hSourceBefore : ∀ i < m, readComplex z.memory source i = readComplex initial.memory source i := by
    intro i hi
    obtain ⟨hr, hi'⟩ := source_outside hi hSep
    exact readComplex_congr source i (hZmem _ hr) (hZmem _ hi')
  have hMem : ∀ addr, addr < destination ∨ destination+2*P ≤ addr →
      (finalState g).memory addr = initial.memory addr := by
    intro addr haddr
    exact (hGmem addr (by rcases haddr with h | h <;> omega)).trans (hZmem addr haddr)
  refine ⟨7+tz+5+tg+2, finalState g, hRun, finalState_halted g, rfl, ?_, by omega⟩
  constructor
  · intro i hi
    by_cases him : i < m
    · have hCopy := hGwords i him
      change readComplex g.memory destination i = readComplex z.memory source (1*i) at hCopy
      rw [one_mul] at hCopy
      exact hCopy.trans ((hSourceBefore i him).trans ((hWords i him).trans
        (truncate_coeff_below m p i him).symm))
    · have hge : m ≤ i := by omega
      have hr : g.memory (destination+2*i) = 0 :=
        (hGmem _ (Or.inr (by omega))).trans (hZzero (2*i) (by omega))
      have hi' : g.memory (destination+2*i+1) = 0 :=
        (hGmem _ (Or.inr (by omega))).trans (by
          simpa only [bridgeState, Nat.add_assoc] using hZzero (2*i+1) (by omega))
      rw [truncate_coeff_above m p i hge]
      apply Complex.ext <;> simp [readComplex, finalState, hr, hi']
  · intro i hi
    obtain ⟨hr, hi'⟩ := source_outside hi hSep
    exact readComplex_congr source i (hMem _ hr) (hMem _ hi')
  · exact hMem
  · have h31 := (hGI 31 (by decide)).trans (by simpa [bridgeState] using hZI 31 (by decide))
    simpa [finalState, setupState, hP] using h31
  · simpa [finalState] using (hGI 16 (by decide)).trans hb16
  · simpa [finalState] using (hGI 17 (by decide)).trans hb17
  · intro i hi
    have he2 : i ≠ 2 := by omega
    have he0 : i ≠ 0 := by omega
    simp only [finalState, Function.update_of_ne he0, Function.update_of_ne he2]
    rw [hGI i (by omega)]
    simp only [bridgeState, Function.update_of_ne (by omega : i ≠ 20),
      Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne he0, Function.update_of_ne he2]
    rw [hZI i (by omega)]
    simp [setupState, Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne he0, Function.update_of_ne (by omega : i ≠ 33),
      Function.update_of_ne (by omega : i ≠ 32), Function.update_of_ne (by omega : i ≠ 31),
      Function.update_of_ne (by omega : i ≠ 30), Function.update_of_ne he2]
  · intro i hi
    exact (hGR i hi).trans (hZR i hi)

theorem padCopyProgram_in_caller (before after : Program) (stop : Instruction)
    (P m source destination : ℕ) (p : Polynomial ℂ) (hm : m ≤ P)
    (hSep : m = 0 ∨ destination+2*P ≤ source ∨ source+2*m ≤ destination)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.indices 0 = P) (hM : initial.indices 1 = m)
    (hS : initial.indices 16 = source) (hD : initial.indices 17 = destination)
    (hWords : ∀ i < m, readComplex initial.memory source i = p.coeff i) :
    ∃ steps final, execute (embedProgram before padCopyProgram after stop) steps initial = some final ∧
      (embedProgram before padCopyProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+40 ∧ PadCopyOutput P m source destination p initial final ∧
      steps ≤ 19*P+27 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hOut, hCost⟩ :=
    padCopyProgram_correct P m source destination p hm hSep {initial with pc := 0} rfl hP hM hS hD hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before padCopyProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before padCopyProgram after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hCost⟩
  exact ⟨hOut.coefficients, hOut.sourceWords, hOut.memory, hOut.count,
    hOut.sourceBase, hOut.destinationBase, hOut.indices, hOut.registers⟩

end NLAPolynomialPadCopy

end
