module

public import SpectralRegularisation.Implementation.NewtonQuotientMachineWork
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork

@[expose] public section

/-! Actual second product and remainder subtraction. The multiplication
program remains an explicitly quantified backend; no fast-cost oracle is
assumed. Original divisor/dividend words are read from preserved buffers. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonRemainderMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLANewtonDivisionAlgebra NLANewtonDivisionRefinement NLANewtonStepMachine
  NLAPolynomialPadCopy Polynomial

def padSetup : Program := [
  .indexAdd 1 1045 2 15, .indexAdd 16 1044 2 16, .indexAdd 17 1030 2 17]
def firstPrefix : Program := initialCode ++ padSetup

def copyBridge (code : Program) : Program := [
  .indexAdd 0 1050 2 (65+code.length), .indexAdd 1 1050 2 (66+code.length),
  .indexAdd 16 1051 2 (67+code.length), .indexAdd 17 1049 2 (68+code.length)]

def accumulateBridge (code : Program) : Program := [
  .indexAdd 0 1050 2 (110+code.length),
  .indexAdd 16 1033 2 (111+code.length), .indexAdd 17 1049 2 (112+code.length),
  .literal 8 (-1) (113+code.length), .literal 9 0 (114+code.length)]

def beforeProduct : Program := firstPrefix ++ padCopyProgram.map
  (relocateInstruction 17 (.indexLiteral 2 0 58)) ++ NLANewtonQuotientMachine.productBridge
def beforeCopy (code : Program) : Program := beforeProduct ++
  code.map (relocateInstruction 64 (.indexLiteral 2 0 (64+code.length))) ++ copyBridge code
def beforeAccumulate (code : Program) : Program := beforeCopy code ++
  padCopyProgram.map (relocateInstruction (68+code.length) (.indexLiteral 2 0 (109+code.length))) ++
  accumulateBridge code
def remainderProgram (code : Program) : Program :=
  embedProgram (beforeAccumulate code) NLAToomWeightedAccumulate.accumulateProgram [] .halt

def afterFirstPad (code : Program) : Program := NLANewtonQuotientMachine.productBridge ++
  code.map (relocateInstruction 64 (.indexLiteral 2 0 (64+code.length))) ++ copyBridge code ++
  padCopyProgram.map (relocateInstruction (68+code.length) (.indexLiteral 2 0 (109+code.length))) ++
  accumulateBridge code ++ NLAToomWeightedAccumulate.accumulateProgram.map
    (relocateInstruction (114+code.length) .halt)
def afterProduct (code : Program) : Program := copyBridge code ++
  padCopyProgram.map (relocateInstruction (68+code.length) (.indexLiteral 2 0 (109+code.length))) ++
  accumulateBridge code ++ NLAToomWeightedAccumulate.accumulateProgram.map
    (relocateInstruction (114+code.length) .halt)
def afterCopy (code : Program) : Program := accumulateBridge code ++
  NLAToomWeightedAccumulate.accumulateProgram.map (relocateInstruction (114+code.length) .halt)

theorem firstPrefix_length : firstPrefix.length = 17 := by decide
theorem beforeProduct_length : beforeProduct.length = 64 := by decide
theorem beforeCopy_length (code : Program) : (beforeCopy code).length = 68+code.length := by
  simp [beforeCopy, beforeProduct_length, copyBridge]; omega
theorem beforeAccumulate_length (code : Program) : (beforeAccumulate code).length = 114+code.length := by
  simp [beforeAccumulate, beforeCopy_length, padCopyProgram_length, accumulateBridge]; omega
theorem remainderProgram_length (code : Program) : (remainderProgram code).length = 141+code.length := by
  have hLen : NLAToomWeightedAccumulate.accumulateProgram.length = 27 := by decide
  simp [remainderProgram, embedProgram, beforeAccumulate_length, hLen]; omega

theorem program_as_firstPad (code : Program) : remainderProgram code =
    embedProgram firstPrefix padCopyProgram (afterFirstPad code) (.indexLiteral 2 0 58) := by
  simp only [remainderProgram, embedProgram, beforeAccumulate_length, firstPrefix_length]
  simp [beforeAccumulate, beforeCopy, beforeProduct, afterFirstPad, List.append_assoc]
theorem program_as_product (code : Program) : remainderProgram code =
    embedProgram beforeProduct code (afterProduct code) (.indexLiteral 2 0 (64+code.length)) := by
  simp only [remainderProgram, embedProgram, beforeAccumulate_length, beforeProduct_length]
  simp [beforeAccumulate, beforeCopy, afterProduct, List.append_assoc]
theorem program_as_copy (code : Program) : remainderProgram code =
    embedProgram (beforeCopy code) padCopyProgram (afterCopy code) (.indexLiteral 2 0 (109+code.length)) := by
  simp only [remainderProgram, embedProgram, beforeAccumulate_length, beforeCopy_length]
  simp [beforeAccumulate, afterCopy, List.append_assoc]

def readyState (s : MachineState) : MachineState :=
  let t := initialState s
  let ix := Function.update t.indices 1 (s.indices 1045)
  let ix := Function.update ix 16 (s.indices 1044)
  {t with pc := 17, indices := Function.update ix 17 (s.indices 1026)}

theorem setup_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (remainderProgram code) 17 s = some (readyState s) := by
  have hGet : ∀ i : Fin 17, (remainderProgram code)[i.val]? = firstPrefix[i.val]? := by
    rw [program_as_firstPad code]
    intro i
    fin_cases i <;> rfl
  have h0 := hGet ⟨0, by decide⟩
  have h1 := hGet ⟨1, by decide⟩
  have h2 := hGet ⟨2, by decide⟩
  have h3 := hGet ⟨3, by decide⟩
  have h4 := hGet ⟨4, by decide⟩
  have h5 := hGet ⟨5, by decide⟩
  have h6 := hGet ⟨6, by decide⟩
  have h7 := hGet ⟨7, by decide⟩
  have h8 := hGet ⟨8, by decide⟩
  have h9 := hGet ⟨9, by decide⟩
  have h10 := hGet ⟨10, by decide⟩
  have h11 := hGet ⟨11, by decide⟩
  have h12 := hGet ⟨12, by decide⟩
  have h13 := hGet ⟨13, by decide⟩
  have h14 := hGet ⟨14, by decide⟩
  have h15 := hGet ⟨15, by decide⟩
  have h16 := hGet ⟨16, by decide⟩
  norm_num [firstPrefix, initialCode, padSetup] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  simp [execute, step, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    hpc, readyState, initialState]

def copyReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1050)
  let ix := Function.update ix 1 (s.indices 1050)
  let ix := Function.update ix 16 (s.indices 1051)
  {s with pc := 68+code.length, indices := Function.update ix 17 (s.indices 1049)}
def accumulateReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1050)
  let ix := Function.update ix 16 (s.indices 1033)
  let ix := Function.update ix 17 (s.indices 1049)
  {s with
    pc := 114+code.length
    indices := ix
    registers := Function.update (Function.update s.registers 8 (-1)) 9 0}

theorem product_bridge_execute (code : Program) (s : MachineState)
    (hStop : (remainderProgram code)[s.pc]? = some (.indexLiteral 2 0 58)) :
    execute (remainderProgram code) 7 s = some (NLANewtonQuotientMachine.productReady s) := by
  have hAfter (j : ℕ) := after_instruction firstPrefix padCopyProgram
    (afterFirstPad code) (.indexLiteral 2 0 58) j
  rw [← program_as_firstPad code] at hAfter
  simp only [firstPrefix_length, padCopyProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  have h4 := hAfter 4
  have h5 := hAfter 5
  norm_num [afterFirstPad, NLANewtonQuotientMachine.productBridge] at h0 h1 h2 h3 h4 h5
  simp [execute, step, hStop, h0, h1, h2, h3, h4, h5, NLANewtonQuotientMachine.productReady]

theorem copy_bridge_execute (code : Program) (s : MachineState)
    (hStop : (remainderProgram code)[s.pc]? = some (.indexLiteral 2 0 (64+code.length))) :
    execute (remainderProgram code) 5 s = some (copyReady code s) := by
  have hAfter (j : ℕ) := after_instruction beforeProduct code
    (afterProduct code) (.indexLiteral 2 0 (64+code.length)) j
  rw [← program_as_product code] at hAfter
  simp only [beforeProduct_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  simp only [afterProduct, copyBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
  have e (j : ℕ) : 64+code.length+j = 64+j+code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  simp [execute, step, hStop, h0, h1, h2, h3, copyReady]

theorem accumulate_bridge_execute (code : Program) (s : MachineState)
    (hStop : (remainderProgram code)[s.pc]? = some (.indexLiteral 2 0 (109+code.length))) :
    execute (remainderProgram code) 6 s = some (accumulateReady code s) := by
  have hAfter (j : ℕ) := after_instruction (beforeCopy code) padCopyProgram
    (afterCopy code) (.indexLiteral 2 0 (109+code.length)) j
  rw [← program_as_copy code] at hAfter
  simp only [beforeCopy_length, padCopyProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  have h4 := hAfter 4
  simp only [afterCopy, accumulateBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3 h4
  have e (j : ℕ) : 68+code.length+41+j = 109+j+code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  rw [e 4] at h4
  simp [execute, step, hStop, h0, h1, h2, h3, h4, accumulateReady]

theorem ready_workspace (P n wb : ℕ) (s : MachineState)
    (hP : s.indices 1024 = P) (hn : s.indices 1025 = n) (hW : s.indices 1026 = wb) :
    Workspace P n wb (readyState s) := by
  have h := initial_workspace P n wb s hP hn hW
  exact h.transport (by
    intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 17),
      Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1)])
theorem copy_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (copyReady code s) := by
  apply h.transport
  intro i hi
  simp [copyReady, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]
theorem accumulate_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (accumulateReady code s) := by
  apply h.transport
  intro i hi
  simp [accumulateReady, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]
theorem bridge_indices (code : Program) (s : MachineState) (i : ℕ) (hi : 1035 ≤ i) :
    (readyState s).indices i = s.indices i ∧
    (copyReady code s).indices i = s.indices i ∧
    (accumulateReady code s).indices i = s.indices i := by
  have hf := (NLANewtonStepMachine.bridge_indices code 0 0 s i hi).1
  simp [readyState, copyReady, accumulateReady, hf,
    Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]

/-- Actual remainder recovery from ordinary source words and the previously
computed quotient table. No evaluated product or remainder is an input. -/
theorem remainderProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock)
    (P M N wb gSource pSource out : ℕ) (hPpos : 0 < P) (hMP : M ≤ P)
    (hN : N ≤ 2*P-1) (hOut : out+2*N ≤ wb)
    (hGSource : gSource+2*M ≤ out) (hPSource : pSource+2*N ≤ out)
    (p g q : Polynomial ℂ) (hg : g.degree < (M : WithBot ℕ))
    (hq : q.degree < (P : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc = 0)
    (hCapacity : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hCountG : initial.indices 1045 = M) (hCountP : initial.indices 1050 = N)
    (hGBase : initial.indices 1044 = gSource) (hPBase : initial.indices 1051 = pSource)
    (hOutput : initial.indices 1049 = out)
    (hGWords : ∀ i < M, readComplex initial.memory gSource i = g.coeff i)
    (hPWords : ∀ i < N, readComplex initial.memory pSource i = p.coeff i)
    (hQWords : ∀ i < P, readComplex initial.memory (wb+2*P) i = q.coeff i) :
    ∃ steps final, execute (remainderProgram code) steps initial = some final ∧
      Halted (remainderProgram code) final ∧ final.pc = 140+code.length ∧
      Workspace P (initial.indices 1025) wb final ∧
      (∀ i < N, readComplex final.memory out i = (p-g*q).coeff i) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = q.coeff i) ∧
      (∀ addr, addr < out ∨ wb+10*P+scratchWords P ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ clock P+19*P+41*N+94 := by
  have hi := ready_workspace P (initial.indices 1025) wb initial hCapacity rfl hW
  have hSetup := setup_execute code initial hpc
  obtain ⟨t1, s1, ex1, stop1, pc1, out1, cost1⟩ :=
    padCopyProgram_in_caller firstPrefix (afterFirstPad code) (.indexLiteral 2 0 58)
      P M gSource wb g hMP (Or.inr (Or.inr (by omega))) (readyState initial)
      (by simp [readyState, firstPrefix_length])
      (by simp [readyState, initialState, hCapacity]) (by simp [readyState, hCountG])
      (by simp [readyState, hGBase]) (by simp [readyState, hW]) hGWords
  rw [← program_as_firstPad code] at ex1 stop1
  have hs1 := hi.transport (fun i hi' => out1.indices i (by omega))
  have hMeta1 (i : ℕ) (hi' : 1035 ≤ i) : s1.indices i = initial.indices i :=
    (out1.indices i (by omega)).trans (bridge_indices code initial i hi').1
  have hBridge1 := product_bridge_execute code s1 stop1
  have hb1 := NLANewtonQuotientMachine.product_workspace hs1
  have hF1 : ∀ i < P, readComplex s1.memory wb i = g.coeff i := by
    simpa only [truncate_eq_self M g hg] using out1.coefficients
  have hQ1 : ∀ i < P, readComplex s1.memory (wb+2*P) i = q.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) wb (2*P) (Or.inr (by omega))
      out1.memory i hi').trans (hQWords i hi')
  have hgP : g.degree < (P : WithBot ℕ) := hg.trans_le (by exact_mod_cast hMP)
  obtain ⟨t2, s2, ex2, stop2, pc2, words2, mem2, ix2, re2, cost2⟩ :=
    backend.run beforeProduct (afterProduct code) (.indexLiteral 2 0 (64+code.length))
      P wb (wb+2*P) (wb+6*P) g q (NLANewtonQuotientMachine.productReady s1)
      hPpos hgP hq (Or.inl (by omega)) (Or.inl (by omega))
      (by simp [NLANewtonQuotientMachine.productReady, beforeProduct_length])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.capacity])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.capacity])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.fbase])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.gbase])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.rbase])
      (by simp [NLANewtonQuotientMachine.productReady, hs1.scratch]; omega) hF1 hQ1
  rw [← program_as_product code] at ex2 stop2
  have hs2 := hb1.transport ix2
  have hMeta2 (i : ℕ) (hi' : 1035 ≤ i) : s2.indices i = initial.indices i :=
    (ix2 i (by omega)).trans
      (((NLANewtonQuotientMachine.bridge_indices code s1 i hi').2.1).trans (hMeta1 i hi'))
  have hBridge2 := copy_bridge_execute code s2 stop2
  have hb2 := copy_workspace code hs2
  have hPNow : ∀ i < N, readComplex s2.memory pSource i = p.coeff i := by
    intro i hi'
    exact (prefix_frame N pSource (wb+6*P) (4*P+scratchWords P) (Or.inl (by omega))
      (by simpa only [Nat.add_assoc, NLANewtonQuotientMachine.productReady] using mem2) i hi').trans ((prefix_frame N pSource wb (2*P) (Or.inl (by omega))
      out1.memory i hi').trans (hPWords i hi'))
  obtain ⟨t3, s3, ex3, stop3, pc3, out3, cost3⟩ :=
    padCopyProgram_in_caller (beforeCopy code) (afterCopy code)
      (.indexLiteral 2 0 (109+code.length)) N N pSource out p (by omega)
      (Or.inr (Or.inr hPSource)) (copyReady code s2)
      (by simp [copyReady, beforeCopy_length])
      (by simp [copyReady, hMeta2 1050 (by decide), hCountP])
      (by simp [copyReady, hMeta2 1050 (by decide), hCountP])
      (by simp [copyReady, hMeta2 1051 (by decide), hPBase])
      (by simp [copyReady, hMeta2 1049 (by decide), hOutput]) hPNow
  rw [← program_as_copy code] at ex3 stop3
  have hs3 := hb2.transport (fun i hi' => out3.indices i (by omega))
  have hMeta3 (i : ℕ) (hi' : 1035 ≤ i) : s3.indices i = initial.indices i :=
    (out3.indices i (by omega)).trans (((bridge_indices code s2 i hi').2.1).trans (hMeta2 i hi'))
  have hBridge3 := accumulate_bridge_execute code s3 stop3
  have hb3 := accumulate_workspace code hs3
  obtain ⟨t4, s4, ex4, stop4, pc4, words4, mem4, count4, ix4, re4, cost4⟩ :=
    NLAToomWeightedAccumulate.accumulateProgram_in_caller (beforeAccumulate code) [] .halt
      N (wb+6*P) out (-1) (accumulateReady code s3)
      (by simp [accumulateReady, beforeAccumulate_length])
      (by simp [accumulateReady, hMeta3 1050 (by decide), hCountP])
      (by simp [accumulateReady, hs3.rbase])
      (by simp [accumulateReady, hMeta3 1049 (by decide), hOutput])
      (by apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue, accumulateReady])
      (Or.inl (by omega))
  change execute (remainderProgram code) t4 (accumulateReady code s3) = some s4 at ex4
  change Halted (remainderProgram code) s4 at stop4
  have hs4 := hb3.transport (fun i hi' => ix4 i (by omega))
  have hR3 : ∀ i < N, readComplex s3.memory (wb+6*P) i = (g*q).coeff i := by
    intro i hi'
    exact (prefix_frame N (wb+6*P) out (2*N) (Or.inr (by omega))
      out3.memory i hi').trans (words2 i (by omega))
  have hQ2 : ∀ i < P, readComplex s2.memory (wb+2*P) i = q.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) (wb+6*P) (4*P+scratchWords P) (Or.inl (by omega))
      (by simpa only [Nat.add_assoc, NLANewtonQuotientMachine.productReady] using mem2) i hi').trans (hQ1 i hi')
  have hQ3 : ∀ i < P, readComplex s3.memory (wb+2*P) i = q.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) out (2*N) (Or.inr (by omega))
      out3.memory i hi').trans (hQ2 i hi')
  have e0 := NLAScalarTrialSelector.execute_trans _ 17 t1 initial _ s1 hSetup ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (17+t1) 7 initial s1 _ e0 hBridge1
  have e2 := NLAScalarTrialSelector.execute_trans _ (17+t1+7) t2 initial _ s2 e1 ex2
  have e3 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2) 5 initial s2 _ e2 hBridge2
  have e4 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+5) t3 initial _ s3 e3 ex3
  have e5 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+5+t3) 6 initial s3 _ e4 hBridge3
  have e6 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+5+t3+6) t4 initial _ s4 e5 ex4
  refine ⟨_, s4, e6, stop4, ?_, hs4, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · simp only [beforeAccumulate_length] at pc4
    omega
  · intro i hi'
    have hv := words4 i hi'
    change readComplex s4.memory out i = readComplex s3.memory out i +
      (-1:ℂ)*readComplex s3.memory (wb+6*P) i at hv
    rw [hR3 i hi', out3.coefficients i hi', truncate_coeff_below N p i hi'] at hv
    simpa only [coeff_sub, coeff_add, coeff_neg, neg_one_mul, sub_eq_add_neg] using hv
  · intro i hi'
    exact (prefix_frame P (wb+2*P) out (2*N) (Or.inr (by omega))
      mem4 i hi').trans (hQ3 i hi')
  · intro addr hAddr
    have a1 : addr < wb ∨ wb+2*P ≤ addr := by rcases hAddr with h' | h' <;> omega
    have a2 : addr < wb+6*P ∨ wb+6*P+4*P+scratchWords P ≤ addr := by rcases hAddr with h' | h' <;> omega
    have ao : addr < out ∨ out+2*N ≤ addr := by rcases hAddr with h' | h' <;> omega
    exact (mem4 addr ao).trans ((out3.memory addr ao).trans
      ((mem2 addr a2).trans (out1.memory addr a1)))
  · intro i hi'
    exact (ix4 i (by omega)).trans (((bridge_indices code s3 i hi').2.2).trans (hMeta3 i hi'))
  · intro i hi'
    have hi8 : i ≠ 8 := by omega
    have hi9 : i ≠ 9 := by omega
    have hf : (accumulateReady code s3).registers i = s3.registers i := by
      simp [accumulateReady, Function.update_of_ne hi8, Function.update_of_ne hi9]
    exact (re4 i (by omega)).trans (hf.trans ((out3.registers i (by omega)).trans
      ((re2 i hi').trans (out1.registers i (by omega)))))

theorem remainderProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock)
    (P M N wb gSource pSource out : ℕ) (hPpos : 0 < P) (hMP : M ≤ P)
    (hN : N ≤ 2*P-1) (hOut : out+2*N ≤ wb)
    (hGSource : gSource+2*M ≤ out) (hPSource : pSource+2*N ≤ out)
    (p g q : Polynomial ℂ) (hg : g.degree < (M : WithBot ℕ))
    (hq : q.degree < (P : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc = before.length)
    (hCapacity : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hCountG : initial.indices 1045 = M) (hCountP : initial.indices 1050 = N)
    (hGBase : initial.indices 1044 = gSource) (hPBase : initial.indices 1051 = pSource)
    (hOutput : initial.indices 1049 = out)
    (hGWords : ∀ i < M, readComplex initial.memory gSource i = g.coeff i)
    (hPWords : ∀ i < N, readComplex initial.memory pSource i = p.coeff i)
    (hQWords : ∀ i < P, readComplex initial.memory (wb+2*P) i = q.coeff i) :
    ∃ steps final, execute (embedProgram before (remainderProgram code) after stop) steps initial = some final ∧
      (embedProgram before (remainderProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(140+code.length) ∧ Workspace P (initial.indices 1025) wb final ∧
      (∀ i < N, readComplex final.memory out i = (p-g*q).coeff i) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = q.coeff i) ∧
      (∀ addr, addr < out ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ clock P+19*P+41*N+94 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hSpace, hRem, hQuot, hMem, hIx, hReal, hCost⟩ :=
    remainderProgram_correct code scratchWords clock backend P M N wb gSource pSource out
      hPpos hMP hN hOut hGSource hPSource p g q hg hq {initial with pc := 0} rfl
      hCapacity hW hCountG hCountP hGBase hPBase hOutput hGWords hPWords hQWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (remainderProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (remainderProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hRem, hQuot, hMem, hIx, hReal, hCost⟩
  exact ⟨hSpace.capacity, hSpace.precision, hSpace.origin, hSpace.fbase,
    hSpace.gbase, hSpace.hbase, hSpace.rbase, hSpace.scratch⟩

end NLANewtonRemainderMachine

end
