module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency
public import SpectralRegularisation.Implementation.NewtonDivisionAlgebraWork

@[expose] public section

/-! Ordinary-array preparation for Newton division. The divisor's actual
degree/effective count are discovered by executed reads and tests; neither
is an input oracle. Reversed divisor and dividend buffers are materialized. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonDivisionPreparation

open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAPolynomialReverseMachine NLANewtonReciprocal NLANewtonDivisionAlgebra Polynomial

def setupCode : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 1050 1041 2 2,
  .indexAdd 1051 1040 2 3,
  .indexAdd 1052 1045 2 4,
  .indexAdd 0 1045 2 5,
  .indexAdd 15 1044 2 6,
  .indexAdd 1048 1047 2 7]

def degreeBridge : Program := [
  .indexAdd 1043 1 2 32,
  .indexAdd 1045 16 2 33,
  .indexSub 1046 1050 1043 34,
  .indexAdd 3 1045 1045 35,
  .indexAdd 1049 1048 3 36,
  .indexAdd 3 1050 1050 37,
  .indexAdd 1026 1049 3 38,
  .indexAdd 0 1045 2 39,
  .indexAdd 15 1044 2 40,
  .indexAdd 16 1048 2 41]

def dividendBridge : Program := [
  .indexAdd 0 1050 2 60,
  .indexAdd 15 1051 2 61,
  .indexAdd 16 1049 2 62]

def finishCode : Program := [
  .indexAdd 1040 1048 2 81,
  .indexAdd 1041 1045 2 82,
  .indexAdd 1042 1046 2 83,
  .halt]

def beforeDivisorReverse : Program := setupCode ++
  degreeProgram.map (relocateInstruction 7 (.indexLiteral 2 0 31)) ++ degreeBridge

def beforeDividendReverse : Program := beforeDivisorReverse ++
  reverseProgram.map (relocateInstruction 41 (.indexLiteral 2 0 59)) ++ dividendBridge

def preparationProgram : Program := embedProgram beforeDividendReverse reverseProgram finishCode
  (.indexLiteral 2 0 80)

def afterDegree : Program := degreeBridge ++
  reverseProgram.map (relocateInstruction 41 (.indexLiteral 2 0 59)) ++ dividendBridge ++
  reverseProgram.map (relocateInstruction 62 (.indexLiteral 2 0 80)) ++ finishCode

def afterDivisorReverse : Program := dividendBridge ++
  reverseProgram.map (relocateInstruction 62 (.indexLiteral 2 0 80)) ++ finishCode

theorem setupCode_length : setupCode.length = 7 := by decide
theorem beforeDivisorReverse_length : beforeDivisorReverse.length = 41 := by decide
theorem beforeDividendReverse_length : beforeDividendReverse.length = 62 := by decide
theorem preparationProgram_length : preparationProgram.length = 84 := by decide

theorem program_as_degree : preparationProgram =
    embedProgram setupCode degreeProgram afterDegree (.indexLiteral 2 0 31) := by decide

theorem program_as_divisorReverse : preparationProgram =
    embedProgram beforeDivisorReverse reverseProgram afterDivisorReverse (.indexLiteral 2 0 59) := by decide

def setupState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1050 (s.indices 1041)
  let ix := Function.update ix 1051 (s.indices 1040)
  let ix := Function.update ix 1052 (s.indices 1045)
  let ix := Function.update ix 0 (s.indices 1045)
  let ix := Function.update ix 15 (s.indices 1044)
  {s with pc := 7, indices := Function.update ix 1048 (s.indices 1047)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute preparationProgram 7 s = some (setupState s) := by
  simp [execute, step, preparationProgram, embedProgram, beforeDividendReverse,
    beforeDivisorReverse, setupCode, hpc, setupState]

def divisorReady (s : MachineState) : MachineState :=
  let d := s.indices 1
  let M := s.indices 16
  let N := s.indices 1050
  let B := s.indices 1048
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1043 d
  let ix := Function.update ix 1045 M
  let ix := Function.update ix 1046 (N-d)
  let ix := Function.update ix 3 (M+M)
  let ix := Function.update ix 1049 (B+(M+M))
  let ix := Function.update ix 3 (N+N)
  let ix := Function.update ix 1026 (B+(M+M)+(N+N))
  let ix := Function.update ix 0 M
  let ix := Function.update ix 15 (s.indices 1044)
  {s with pc := 41, indices := Function.update ix 16 B}

theorem degree_bridge_execute (s : MachineState) (hpc : s.pc = 30) :
    execute preparationProgram 11 s = some (divisorReady s) := by
  have hat : ∀ i : Fin 11, preparationProgram[30+i.val]? =
      ((.indexLiteral 2 0 31)::degreeBridge)[i.val]? := by decide
  have h0 := hat ⟨0, by decide⟩
  have h1 := hat ⟨1, by decide⟩
  have h2 := hat ⟨2, by decide⟩
  have h3 := hat ⟨3, by decide⟩
  have h4 := hat ⟨4, by decide⟩
  have h5 := hat ⟨5, by decide⟩
  have h6 := hat ⟨6, by decide⟩
  have h7 := hat ⟨7, by decide⟩
  have h8 := hat ⟨8, by decide⟩
  have h9 := hat ⟨9, by decide⟩
  have h10 := hat ⟨10, by decide⟩
  norm_num [degreeBridge] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp [execute, step, hpc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    divisorReady, Function.update_idem]

def dividendReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1050)
  let ix := Function.update ix 15 (s.indices 1051)
  {s with pc := 62, indices := Function.update ix 16 (s.indices 1049)}

theorem dividend_bridge_execute (s : MachineState) (hpc : s.pc = 58) :
    execute preparationProgram 4 s = some (dividendReady s) := by
  simp [execute, step, preparationProgram, embedProgram, beforeDividendReverse,
    beforeDivisorReverse, setupCode, degreeBridge, dividendBridge, degreeProgram, reverseProgram,
    relocateInstruction, hpc, dividendReady]

def finishedState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1040 (s.indices 1048)
  let ix := Function.update ix 1041 (s.indices 1045)
  {s with pc := 83, indices := Function.update ix 1042 (s.indices 1046)}

theorem finish_execute (s : MachineState) (hpc : s.pc = 79) :
    execute preparationProgram 4 s = some (finishedState s) := by
  simp [execute, step, preparationProgram, embedProgram, beforeDividendReverse,
    beforeDivisorReverse, setupCode, degreeBridge, dividendBridge, finishCode, degreeProgram, reverseProgram,
    relocateInstruction, hpc, finishedState]

theorem finished_halted (s : MachineState) : Halted preparationProgram (finishedState s) := by
  simp [Halted, preparationProgram, embedProgram, beforeDividendReverse,
    beforeDivisorReverse, setupCode, degreeBridge, dividendBridge, finishCode, degreeProgram, reverseProgram,
    relocateInstruction, finishedState]

theorem effective_reverse (g : Polynomial ℂ) (hg : g.Monic) :
    truncate (g.natDegree+1) (reflect g.natDegree g) = g.reverse := by
  have hDegree : g.degree < ((g.natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hg.ne_zero]
    exact_mod_cast Nat.lt_succ_self g.natDegree
  rw [truncate_eq_self (g.natDegree+1) _ (by
    simpa using reflect_support (g.natDegree+1) g (by omega) hDegree)]
  rfl

structure Layout (N Uq psrc qsrc B : ℕ) (g : Polynomial ℂ) (s : MachineState) : Prop where
  degree : s.indices 1043 = g.natDegree
  count : s.indices 1045 = g.natDegree+1
  quotientCount : s.indices 1046 = N-g.natDegree
  origin : s.indices 1047 = B
  divisorBuffer : s.indices 1048 = B
  dividendBuffer : s.indices 1049 = B+2*(g.natDegree+1)
  workspace : s.indices 1026 = B+2*(g.natDegree+1)+2*N
  dividendCount : s.indices 1050 = N
  dividendSource : s.indices 1051 = psrc
  originalDivisorCount : s.indices 1052 = Uq
  divisorSource : s.indices 1044 = qsrc

theorem Layout.transport {N Uq psrc qsrc B : ℕ} {g : Polynomial ℂ} {s s' : MachineState}
    (h : Layout N Uq psrc qsrc B g s)
    (hf : ∀ i, 1024 ≤ i → s'.indices i = s.indices i) : Layout N Uq psrc qsrc B g s' := by
  exact ⟨(hf _ (by decide)).trans h.degree, (hf _ (by decide)).trans h.count,
    (hf _ (by decide)).trans h.quotientCount, (hf _ (by decide)).trans h.origin,
    (hf _ (by decide)).trans h.divisorBuffer, (hf _ (by decide)).trans h.dividendBuffer,
    (hf _ (by decide)).trans h.workspace, (hf _ (by decide)).trans h.dividendCount,
    (hf _ (by decide)).trans h.dividendSource, (hf _ (by decide)).trans h.originalDivisorCount,
    (hf _ (by decide)).trans h.divisorSource⟩

theorem dividendReady_layout {N Uq psrc qsrc B : ℕ} {g : Polynomial ℂ} {s : MachineState}
    (h : Layout N Uq psrc qsrc B g s) : Layout N Uq psrc qsrc B g (dividendReady s) := by
  apply h.transport
  intro i hi
  simp [dividendReady, Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]

theorem finishedState_layout {N Uq psrc qsrc B : ℕ} {g : Polynomial ℂ} {s : MachineState}
    (h : Layout N Uq psrc qsrc B g s) : Layout N Uq psrc qsrc B g (finishedState s) := by
  exact ⟨by simpa [finishedState] using h.degree,
    by simpa [finishedState] using h.count,
    by simpa [finishedState] using h.quotientCount,
    by simpa [finishedState] using h.origin,
    by simpa [finishedState] using h.divisorBuffer,
    by simpa [finishedState] using h.dividendBuffer,
    by simpa [finishedState] using h.workspace,
    by simpa [finishedState] using h.dividendCount,
    by simpa [finishedState] using h.dividendSource,
    by simpa [finishedState] using h.originalDivisorCount,
    by simpa [finishedState] using h.divisorSource⟩

theorem read_prefix_frame {memory memory' : ℕ → ℝ} (count source out span : ℕ)
    (hSep : source+2*count ≤ out ∨ out+span ≤ source)
    (hMem : ∀ addr, addr < out ∨ out+span ≤ addr → memory' addr = memory addr) :
    ∀ i < count, readComplex memory' source i = readComplex memory source i := by
  intro i hi
  apply Complex.ext
  · change memory' (source+2*i) = memory (source+2*i)
    apply hMem; rcases hSep with h | h <;> omega
  · change memory' (source+2*i+1) = memory (source+2*i+1)
    apply hMem; rcases hSep with h | h <;> omega

theorem setupState_indices (s : MachineState) (i : ℕ) (hi : 1053 ≤ i) :
    (setupState s).indices i = s.indices i := by
  simp [setupState, Function.update_of_ne (by omega : i ≠ 1048),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 1052), Function.update_of_ne (by omega : i ≠ 1051),
    Function.update_of_ne (by omega : i ≠ 1050), Function.update_of_ne (by omega : i ≠ 2)]

theorem divisorReady_indices (s : MachineState) (i : ℕ) (hi : 1053 ≤ i) :
    (divisorReady s).indices i = s.indices i := by
  simp [divisorReady, Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 1026), Function.update_of_ne (by omega : i ≠ 3),
    Function.update_of_ne (by omega : i ≠ 1049), Function.update_of_ne (by omega : i ≠ 1046),
    Function.update_of_ne (by omega : i ≠ 1045), Function.update_of_ne (by omega : i ≠ 1043),
    Function.update_of_ne (by omega : i ≠ 2)]

theorem dividendReady_indices (s : MachineState) (i : ℕ) (hi : 1053 ≤ i) :
    (dividendReady s).indices i = s.indices i := by
  simp [dividendReady, Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]

theorem finishedState_indices (s : MachineState) (i : ℕ) (hi : 1053 ≤ i) :
    (finishedState s).indices i = s.indices i := by
  simp [finishedState, Function.update_of_ne (by omega : i ≠ 1042),
    Function.update_of_ne (by omega : i ≠ 1041), Function.update_of_ne (by omega : i ≠ 1040),
    Function.update_of_ne (by omega : i ≠ 2)]

/-- The actual divisor degree is computed from ordinary words, and both
reversals are actually written. Padded inputs and empty dividend arrays
are included; the original arrays lie before the workspace. -/
theorem preparationProgram_correct (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p g : Polynomial ℂ) (hg : g.Monic) (hDegree : g.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hP : initial.indices 1040 = psrc) (hQ : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = g.coeff i) :
    ∃ steps final, execute preparationProgram steps initial = some final ∧
      Halted preparationProgram final ∧ final.pc = 83 ∧ Layout N Uq psrc qsrc B g final ∧
      g.natDegree+1 ≤ Uq ∧
      final.indices 1040 = B ∧ final.indices 1041 = g.natDegree+1 ∧
      final.indices 1042 = N-g.natDegree ∧
      (∀ i < g.natDegree+1, readComplex final.memory B i = g.reverse.coeff i) ∧
      (∀ i < N, readComplex final.memory (B+2*(g.natDegree+1)) i =
        (truncate N (reflect (N-1) p)).coeff i) ∧
      (∀ addr, addr < B ∨ B+2*(g.natDegree+1)+2*N ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1053 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 23*Uq+11*N+50 := by
  let M := g.natDegree+1
  have hSetup := setup_execute initial hpc
  obtain ⟨td, sd, exd, stopd, pcd, outd, hEff, hRawCount, costd⟩ :=
    degreeProgram_in_caller setupCode afterDegree (.indexLiteral 2 0 31) Uq qsrc g (setupState initial)
      (by simp [setupState, setupCode_length]) (by simp [setupState, hUq])
      (by simp [setupState, hQ]) hDegree hQWords
  rw [← program_as_degree] at exd stopd
  have hsdpc : sd.pc = 30 := by simpa [setupCode_length] using pcd
  have hsdCount : sd.indices 16 = M := by simpa [M, hg.ne_zero] using outd.count
  have hMLe : M ≤ Uq := by simpa [hsdCount] using hEff
  have hSaved (i : ℕ) (hi : 6 ≤ i) (hi16 : i ≠ 16) := outd.indices i hi hi16
  have h1050 : sd.indices 1050 = N := by simpa [setupState, hN] using hSaved 1050 (by decide) (by decide)
  have h1051 : sd.indices 1051 = psrc := by simpa [setupState, hP] using hSaved 1051 (by decide) (by decide)
  have h1052 : sd.indices 1052 = Uq := by simpa [setupState, hUq] using hSaved 1052 (by decide) (by decide)
  have h1044 : sd.indices 1044 = qsrc := by simpa [setupState, hQ] using hSaved 1044 (by decide) (by decide)
  have h1047 : sd.indices 1047 = B := by simpa [setupState, hB] using hSaved 1047 (by decide) (by decide)
  have h1048 : sd.indices 1048 = B := by simpa [setupState, hB] using hSaved 1048 (by decide) (by decide)
  have hBridgeQ := degree_bridge_execute sd hsdpc
  have hLayout : Layout N Uq psrc qsrc B g (divisorReady sd) := by
    constructor <;> simp [divisorReady, outd.degree, hsdCount, h1050, h1051, h1052, h1044, h1047, h1048, M] <;> omega
  have hSepQ : Disjoint (Set.Ico qsrc (qsrc+2*M)) (Set.Ico B (B+2*M)) := by
    apply Set.disjoint_left.mpr
    intro addr ha hb
    change qsrc ≤ addr ∧ addr < qsrc+2*M at ha
    change B ≤ addr ∧ addr < B+2*M at hb
    omega
  have hQNow : ∀ i < M, readComplex (divisorReady sd).memory qsrc i = g.coeff i := by
    intro i hi
    simpa only [divisorReady, outd.memory, setupState] using hQWords i (lt_of_lt_of_le hi hMLe)
  obtain ⟨sq, exq, stopq, pcq, outq⟩ :=
    reverseProgram_in_caller beforeDivisorReverse afterDivisorReverse (.indexLiteral 2 0 59)
      M qsrc B g (divisorReady sd) hSepQ
      (by simp [divisorReady, beforeDivisorReverse_length])
      (by simp [divisorReady, hsdCount]) (by simp [divisorReady, h1044])
      (by simp [divisorReady, h1048]) hQNow
  rw [← program_as_divisorReverse] at exq stopq
  have hsqpc : sq.pc = 58 := by simpa [beforeDivisorReverse_length] using pcq
  have hLq := hLayout.transport (fun i hi => outq.indices i (by omega))
  have hBridgeP := dividend_bridge_execute sq hsqpc
  have hLP := dividendReady_layout hLq
  have hSepP : Disjoint (Set.Ico psrc (psrc+2*N)) (Set.Ico (B+2*M) (B+2*M+2*N)) := by
    apply Set.disjoint_left.mpr
    intro addr ha hb
    change psrc ≤ addr ∧ addr < psrc+2*N at ha
    change B+2*M ≤ addr ∧ addr < B+2*M+2*N at hb
    omega
  have hPNow : ∀ i < N, readComplex (dividendReady sq).memory psrc i = p.coeff i := by
    intro i hi
    have hm := read_prefix_frame N psrc B (2*M) (Or.inl hPBefore) outq.memory i hi
    have ho : readComplex (divisorReady sd).memory psrc i = p.coeff i := by
      simpa only [divisorReady, outd.memory, setupState] using hPWords i hi
    exact hm.trans ho
  obtain ⟨sp, exp, stopp, pcp, outp⟩ :=
    reverseProgram_in_caller beforeDividendReverse finishCode (.indexLiteral 2 0 80)
      N psrc (B+2*M) p (dividendReady sq) hSepP
      (by simp [dividendReady, beforeDividendReverse_length])
      (by simpa [dividendReady] using hLq.dividendCount)
      (by simpa [dividendReady] using hLq.dividendSource)
      (by simpa [dividendReady, M] using hLq.dividendBuffer) hPNow
  change execute preparationProgram (11*N+7) (dividendReady sq) = some sp at exp
  have hsppc : sp.pc = 79 := by simpa [beforeDividendReverse_length] using pcp
  have hLp := hLP.transport (fun i hi => outp.indices i (by omega))
  have hFinish := finish_execute sp hsppc
  have hFinal := finishedState_layout hLp
  have hQData : ∀ i < M, readComplex sq.memory B i = g.reverse.coeff i := by
    simpa [M, effective_reverse g hg] using outq.coefficients
  have hQFinal : ∀ i < M, readComplex sp.memory B i = g.reverse.coeff i := by
    intro i hi
    exact (read_prefix_frame M B (B+2*M) (2*N) (Or.inl (by omega)) outp.memory i hi).trans (hQData i hi)
  have e0 := NLAScalarTrialSelector.execute_trans _ 7 td initial (setupState initial) sd hSetup exd
  have e1 := NLAScalarTrialSelector.execute_trans _ (7+td) 11 initial sd (divisorReady sd) e0 hBridgeQ
  have e2 := NLAScalarTrialSelector.execute_trans _ (7+td+11) (11*M+7) initial _ sq e1 exq
  have e3 := NLAScalarTrialSelector.execute_trans _ (7+td+11+(11*M+7)) 4 initial sq (dividendReady sq) e2 hBridgeP
  have e4 := NLAScalarTrialSelector.execute_trans _ (7+td+11+(11*M+7)+4) (11*N+7) initial _ sp e3 exp
  have e5 := NLAScalarTrialSelector.execute_trans _ (7+td+11+(11*M+7)+4+(11*N+7)) 4 initial sp (finishedState sp) e4 hFinish
  refine ⟨_, finishedState sp, e5, finished_halted sp, rfl, hFinal, hMLe,
    ?_, ?_, ?_, hQFinal, outp.coefficients, ?_, ?_, ?_, by omega⟩
  · simpa [finishedState] using hLp.divisorBuffer
  · simpa [finishedState] using hLp.count
  · simpa [finishedState] using hLp.quotientCount
  · intro addr hAddr
    have hp : addr < B+2*M ∨ B+2*M+2*N ≤ addr := by rcases hAddr with h | h <;> omega
    have hq : addr < B ∨ B+2*M ≤ addr := by rcases hAddr with h | h <;> omega
    exact (outp.memory addr hp).trans ((outq.memory addr hq).trans (congrFun outd.memory addr))
  · intro i hi
    calc
      (finishedState sp).indices i = sp.indices i := finishedState_indices sp i hi
      _ = (dividendReady sq).indices i := outp.indices i (by omega)
      _ = sq.indices i := dividendReady_indices sq i hi
      _ = (divisorReady sd).indices i := outq.indices i (by omega)
      _ = sd.indices i := divisorReady_indices sd i hi
      _ = (setupState initial).indices i := outd.indices i (by omega) (by omega)
      _ = initial.indices i := setupState_indices initial i hi
  · intro i hi
    exact (outp.registers i (by omega)).trans ((outq.registers i (by omega)).trans (outd.registers i hi))

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction)
    (N Uq psrc qsrc B : ℕ) (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p g : Polynomial ℂ) (hg : g.Monic) (hDegree : g.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hP : initial.indices 1040 = psrc) (hQ : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (embedProgram before preparationProgram after stop) steps initial = some final ∧
      (embedProgram before preparationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+83 ∧ Layout N Uq psrc qsrc B g final ∧ g.natDegree+1 ≤ Uq ∧
      final.indices 1040 = B ∧ final.indices 1041 = g.natDegree+1 ∧
      final.indices 1042 = N-g.natDegree ∧
      (∀ i < g.natDegree+1, readComplex final.memory B i = g.reverse.coeff i) ∧
      (∀ i < N, readComplex final.memory (B+2*(g.natDegree+1)) i =
        (truncate N (reflect (N-1) p)).coeff i) ∧
      (∀ addr, addr < B ∨ B+2*(g.natDegree+1)+2*N ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1053 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 23*Uq+11*N+50 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hLayout, hEff, hSource, hCount, hTarget, hQR, hPR,
      hMem, hIx, hReal, hCost⟩ :=
    preparationProgram_correct N Uq psrc qsrc B hPBefore hQBefore p g hg hDegree
      {initial with pc := 0} rfl hN hUq hP hQ hB hPWords hQWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before preparationProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before preparationProgram after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hEff, hSource, hCount, hTarget,
    hQR, hPR, hMem, hIx, hReal, hCost⟩
  exact ⟨hLayout.degree, hLayout.count, hLayout.quotientCount, hLayout.origin,
    hLayout.divisorBuffer, hLayout.dividendBuffer, hLayout.workspace,
    hLayout.dividendCount, hLayout.dividendSource, hLayout.originalDivisorCount, hLayout.divisorSource⟩

end NLANewtonDivisionPreparation

end
