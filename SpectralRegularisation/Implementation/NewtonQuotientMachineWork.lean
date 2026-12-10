module

public import SpectralRegularisation.Implementation.NewtonDivisionPreparationWork
public import SpectralRegularisation.Implementation.TruncatedReciprocalMachineWork
public import SpectralRegularisation.Implementation.NewtonDivisionRefinementWork

@[expose] public section

/-! Internal actual quotient stage. The previously computed reciprocal and
reversed dividend tables are explicit entry promises at this layer. The
full division caller will discharge them by the checked preceding programs. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonQuotientMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLANewtonDivisionAlgebra NLANewtonDivisionRefinement NLANewtonStepMachine
  NLANewtonDivisionPreparation NLATruncatedReciprocalMachine NLAPolynomialPadCopy
  NLAPolynomialReverseMachine Polynomial

def padSetup : Program := [
  .indexAdd 1 1046 2 15, .indexAdd 16 1049 2 16, .indexAdd 17 1030 2 17]
def firstPrefix : Program := NLANewtonStepMachine.initialCode ++ padSetup

def productBridge : Program := [
  .indexAdd 0 1024 2 59, .indexAdd 1 1024 2 60,
  .indexAdd 15 1030 2 61, .indexAdd 16 1031 2 62,
  .indexAdd 17 1033 2 63, .indexAdd 18 1034 2 64]

def reverseBridge (code : Program) : Program := [
  .indexAdd 0 1046 2 (65+code.length), .indexAdd 15 1033 2 (66+code.length),
  .indexAdd 16 1032 2 (67+code.length)]

def finalBridge (code : Program) : Program := [
  .indexAdd 0 1024 2 (86+code.length), .indexAdd 1 1046 2 (87+code.length),
  .indexAdd 16 1032 2 (88+code.length), .indexAdd 17 1031 2 (89+code.length)]

def beforeProduct : Program := firstPrefix ++
  padCopyProgram.map (relocateInstruction 17 (.indexLiteral 2 0 58)) ++ productBridge
def beforeReverse (code : Program) : Program := beforeProduct ++
  code.map (relocateInstruction 64 (.indexLiteral 2 0 (64+code.length))) ++ reverseBridge code
def beforeFinalPad (code : Program) : Program := beforeReverse code ++
  reverseProgram.map (relocateInstruction (67+code.length) (.indexLiteral 2 0 (85+code.length))) ++ finalBridge code

def quotientProgram (code : Program) : Program :=
  embedProgram (beforeFinalPad code) padCopyProgram [] .halt

def afterFirstPad (code : Program) : Program := productBridge ++
  code.map (relocateInstruction 64 (.indexLiteral 2 0 (64+code.length))) ++ reverseBridge code ++
  reverseProgram.map (relocateInstruction (67+code.length) (.indexLiteral 2 0 (85+code.length))) ++
  finalBridge code ++ padCopyProgram.map (relocateInstruction (89+code.length) .halt)
def afterProduct (code : Program) : Program := reverseBridge code ++
  reverseProgram.map (relocateInstruction (67+code.length) (.indexLiteral 2 0 (85+code.length))) ++
  finalBridge code ++ padCopyProgram.map (relocateInstruction (89+code.length) .halt)
def afterReverse (code : Program) : Program := finalBridge code ++
  padCopyProgram.map (relocateInstruction (89+code.length) .halt)

theorem firstPrefix_length : firstPrefix.length = 17 := by decide
theorem beforeProduct_length : beforeProduct.length = 64 := by decide
theorem beforeReverse_length (code : Program) : (beforeReverse code).length = 67+code.length := by
  simp [beforeReverse, beforeProduct_length, reverseBridge]; omega
theorem beforeFinalPad_length (code : Program) : (beforeFinalPad code).length = 89+code.length := by
  simp [beforeFinalPad, beforeReverse_length, reverseProgram_length, finalBridge]; omega
theorem quotientProgram_length (code : Program) : (quotientProgram code).length = 130+code.length := by
  simp [quotientProgram, embedProgram, beforeFinalPad_length, padCopyProgram_length]; omega

theorem program_as_firstPad (code : Program) : quotientProgram code =
    embedProgram firstPrefix padCopyProgram (afterFirstPad code) (.indexLiteral 2 0 58) := by
  simp only [quotientProgram, embedProgram, beforeFinalPad_length, firstPrefix_length]
  simp [beforeFinalPad, beforeReverse, beforeProduct, afterFirstPad, List.append_assoc]
theorem program_as_product (code : Program) : quotientProgram code =
    embedProgram beforeProduct code (afterProduct code) (.indexLiteral 2 0 (64+code.length)) := by
  simp only [quotientProgram, embedProgram, beforeFinalPad_length, beforeProduct_length]
  simp [beforeFinalPad, beforeReverse, afterProduct, List.append_assoc]
theorem program_as_reverse (code : Program) : quotientProgram code =
    embedProgram (beforeReverse code) reverseProgram (afterReverse code) (.indexLiteral 2 0 (85+code.length)) := by
  simp only [quotientProgram, embedProgram, beforeFinalPad_length, beforeReverse_length]
  simp [beforeFinalPad, afterReverse, List.append_assoc]

def readyState (s : MachineState) : MachineState :=
  let t := NLANewtonStepMachine.initialState s
  let ix := Function.update t.indices 1 (s.indices 1046)
  let ix := Function.update ix 16 (s.indices 1049)
  {t with pc := 17, indices := Function.update ix 17 (s.indices 1026)}

theorem setup_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (quotientProgram code) 17 s = some (readyState s) := by
  have hGet : ∀ i : Fin 17, (quotientProgram code)[i.val]? = firstPrefix[i.val]? := by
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
  norm_num [firstPrefix, NLANewtonStepMachine.initialCode, padSetup] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  simp [execute, step, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hpc, readyState,
    NLANewtonStepMachine.initialState]

def productReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1024)
  let ix := Function.update ix 1 (s.indices 1024)
  let ix := Function.update ix 15 (s.indices 1030)
  let ix := Function.update ix 16 (s.indices 1031)
  let ix := Function.update ix 17 (s.indices 1033)
  {s with pc := 64, indices := Function.update ix 18 (s.indices 1034)}

def reverseReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1046)
  let ix := Function.update ix 15 (s.indices 1033)
  {s with pc := 67+code.length, indices := Function.update ix 16 (s.indices 1032)}

def finalReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1024)
  let ix := Function.update ix 1 (s.indices 1046)
  let ix := Function.update ix 16 (s.indices 1032)
  {s with pc := 89+code.length, indices := Function.update ix 17 (s.indices 1031)}

theorem product_bridge_execute (code : Program) (s : MachineState)
    (hStop : (quotientProgram code)[s.pc]? = some (.indexLiteral 2 0 58)) :
    execute (quotientProgram code) 7 s = some (productReady s) := by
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
  norm_num [afterFirstPad, productBridge] at h0 h1 h2 h3 h4 h5
  simp [execute, step, hStop, h0, h1, h2, h3, h4, h5, productReady]

theorem reverse_bridge_execute (code : Program) (s : MachineState)
    (hStop : (quotientProgram code)[s.pc]? = some (.indexLiteral 2 0 (64+code.length))) :
    execute (quotientProgram code) 4 s = some (reverseReady code s) := by
  have hAfter (j : ℕ) := after_instruction beforeProduct code
    (afterProduct code) (.indexLiteral 2 0 (64+code.length)) j
  rw [← program_as_product code] at hAfter
  simp only [beforeProduct_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  simp only [afterProduct, reverseBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2
  have e (j : ℕ) : 64+code.length+j = 64+j+code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  simp [execute, step, hStop, h0, h1, h2, reverseReady]

theorem final_bridge_execute (code : Program) (s : MachineState)
    (hStop : (quotientProgram code)[s.pc]? = some (.indexLiteral 2 0 (85+code.length))) :
    execute (quotientProgram code) 5 s = some (finalReady code s) := by
  have hAfter (j : ℕ) := after_instruction (beforeReverse code) reverseProgram
    (afterReverse code) (.indexLiteral 2 0 (85+code.length)) j
  rw [← program_as_reverse code] at hAfter
  simp only [beforeReverse_length, reverseProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  simp only [afterReverse, finalBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
  have e (j : ℕ) : 67+code.length+18+j = 85+j+code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  simp [execute, step, hStop, h0, h1, h2, h3, finalReady]

theorem ready_workspace (P n wb : ℕ) (s : MachineState)
    (hP : s.indices 1024 = P) (hn : s.indices 1025 = n) (hW : s.indices 1026 = wb) :
    Workspace P n wb (readyState s) := by
  have h := initial_workspace P n wb s hP hn hW
  exact h.transport (by
    intro i hi
    simp [readyState, Function.update_of_ne (by omega : i ≠ 17),
      Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1)])

theorem product_workspace {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (productReady s) := by
  apply h.transport
  intro i hi
  simp [productReady, Function.update_of_ne (by omega : i ≠ 18),
    Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

theorem reverse_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (reverseReady code s) := by
  apply h.transport
  intro i hi
  simp [reverseReady, Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]

theorem final_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (finalReady code s) := by
  apply h.transport
  intro i hi
  simp [finalReady, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

theorem bridge_indices (code : Program) (s : MachineState) (i : ℕ) (hi : 1035 ≤ i) :
    (readyState s).indices i = s.indices i ∧
    (productReady s).indices i = s.indices i ∧
    (reverseReady code s).indices i = s.indices i ∧
    (finalReady code s).indices i = s.indices i := by
  have hf := (NLANewtonStepMachine.bridge_indices code 0 0 s i hi).1
  simp [readyState, productReady, reverseReady, finalReady, hf,
    Function.update_of_ne (by omega : i ≠ 18), Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 15),
    Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 0),
    Function.update_of_ne (by omega : i ≠ 2)]

theorem quotient_from_truncated_product (N : ℕ) (p g h : Polynomial ℂ) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ))
    (hh : ReciprocalPrecision (N-g.natDegree) g.reverse h) :
    truncate (N-g.natDegree) (reflect (N-g.natDegree-1)
      (truncate (N-g.natDegree) (reflect (N-1) p)*h)) = p /ₘ g := by
  by_cases hN : g.natDegree < N
  · rw [reflected_prefix, ← truncate_product_left]
    exact quotient_from_reciprocal_precision N p g h hg hN hp hh
  · have hL : N-g.natDegree = 0 := by omega
    rw [hL, truncate_zero_count]
    exact (low_count_division N p g hg (by omega) hp).1.symm

theorem quotient_support_all (N : ℕ) (p g : Polynomial ℂ) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) : (p /ₘ g).degree < ((N-g.natDegree : ℕ) : WithBot ℕ) := by
  by_cases hN : g.natDegree < N
  · exact quotient_support N p g hg hN hp
  · have hQ := (low_count_division N p g hg (by omega) hp).1
    simp [hQ]

/-- Actual finite-prefix quotient stage. The source prefix and reciprocal
table are supplied by the preceding checked programs in the full client. -/
theorem quotientProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (P L wb source : ℕ)
    (hPpos : 0 < P) (hLP : L ≤ P) (hBefore : source+2*L ≤ wb)
    (a h : Polynomial ℂ) (hh : h.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hL : initial.indices 1046 = L) (hSource : initial.indices 1049 = source)
    (hA : ∀ i < L, readComplex initial.memory source i = a.coeff i)
    (hH : ∀ i < P, readComplex initial.memory (wb+2*P) i = h.coeff i) :
    ∃ steps final, execute (quotientProgram code) steps initial = some final ∧
      Halted (quotientProgram code) final ∧ final.pc = 129+code.length ∧
      Workspace P (initial.indices 1025) wb final ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i =
        (truncate L (reflect (L-1) (truncate L a*h))).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+10*P+scratchWords P ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ clock P+38*P+11*L+94 := by
  let F : Polynomial ℂ := truncate L a
  let Q : Polynomial ℂ := truncate L (reflect (L-1) (F*h))
  have hi := ready_workspace P (initial.indices 1025) wb initial hP rfl hW
  have hSetup := setup_execute code initial hpc
  obtain ⟨t1, s1, ex1, stop1, pc1, out1, cost1⟩ :=
    padCopyProgram_in_caller firstPrefix (afterFirstPad code) (.indexLiteral 2 0 58)
      P L source wb a hLP (Or.inr (Or.inr hBefore)) (readyState initial)
      (by simp [readyState, firstPrefix_length])
      (by simp [readyState, initialState, hP]) (by simp [readyState, hL])
      (by simp [readyState, hSource]) (by simp [readyState, hW]) hA
  rw [← program_as_firstPad code] at ex1 stop1
  have hs1 := hi.transport (fun i hi' => out1.indices i (by omega))
  have hMeta1 (i : ℕ) (hi' : 1035 ≤ i) : s1.indices i = initial.indices i :=
    (out1.indices i (by omega)).trans (bridge_indices code initial i hi').1
  have hBridge1 := product_bridge_execute code s1 stop1
  have hb1 := product_workspace hs1
  have hF1 : ∀ i < P, readComplex s1.memory wb i = F.coeff i := out1.coefficients
  have hH1 : ∀ i < P, readComplex s1.memory (wb+2*P) i = h.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) wb (2*P) (Or.inr (by omega))
      out1.memory i hi').trans (hH i hi')
  have hFDegree : F.degree < (P : WithBot ℕ) :=
    (truncate_degree L a).trans_le (by exact_mod_cast hLP)
  obtain ⟨t2, s2, ex2, stop2, pc2, words2, mem2, ix2, re2, cost2⟩ :=
    backend.run beforeProduct (afterProduct code) (.indexLiteral 2 0 (64+code.length))
      P wb (wb+2*P) (wb+6*P) F h (productReady s1) hPpos hFDegree hh
      (Or.inl (by omega)) (Or.inl (by omega))
      (by simp [productReady, beforeProduct_length])
      (by simp [productReady, hs1.capacity]) (by simp [productReady, hs1.capacity])
      (by simp [productReady, hs1.fbase]) (by simp [productReady, hs1.gbase])
      (by simp [productReady, hs1.rbase]) (by simp [productReady, hs1.scratch]; omega)
      hF1 hH1
  rw [← program_as_product code] at ex2 stop2
  have hs2 := hb1.transport ix2
  have hMeta2 (i : ℕ) (hi' : 1035 ≤ i) : s2.indices i = initial.indices i :=
    (ix2 i (by omega)).trans (((bridge_indices code s1 i hi').2.1).trans (hMeta1 i hi'))
  have hBridge2 := reverse_bridge_execute code s2 stop2
  have hb2 := reverse_workspace code hs2
  have hSep : Disjoint (Set.Ico (wb+6*P) (wb+6*P+2*L))
      (Set.Ico (wb+4*P) (wb+4*P+2*L)) := by
    apply Set.disjoint_left.mpr
    intro addr ha hb
    change wb+6*P ≤ addr ∧ addr < wb+6*P+2*L at ha
    change wb+4*P ≤ addr ∧ addr < wb+4*P+2*L at hb
    omega
  obtain ⟨s3, ex3, stop3, pc3, out3⟩ :=
    reverseProgram_in_caller (beforeReverse code) (afterReverse code)
      (.indexLiteral 2 0 (85+code.length)) L (wb+6*P) (wb+4*P) (F*h)
      (reverseReady code s2) hSep
      (by simp [reverseReady, beforeReverse_length])
      (by simp [reverseReady, hMeta2 1046 (by decide), hL])
      (by simp [reverseReady, hs2.rbase]) (by simp [reverseReady, hs2.hbase])
      (fun i hi' => words2 i (by omega))
  rw [← program_as_reverse code] at ex3 stop3
  have hs3 := hb2.transport (fun i hi' => out3.indices i (by omega))
  have hMeta3 (i : ℕ) (hi' : 1035 ≤ i) : s3.indices i = initial.indices i :=
    (out3.indices i (by omega)).trans (((bridge_indices code s2 i hi').2.2.1).trans (hMeta2 i hi'))
  have hBridge3 := final_bridge_execute code s3 stop3
  have hb3 := final_workspace code hs3
  obtain ⟨t4, s4, ex4, stop4, pc4, out4, cost4⟩ :=
    padCopyProgram_in_caller (beforeFinalPad code) [] .halt P L (wb+4*P) (wb+2*P)
      Q hLP (Or.inr (Or.inl (by omega))) (finalReady code s3)
      (by simp [finalReady, beforeFinalPad_length])
      (by simp [finalReady, hs3.capacity])
      (by simp [finalReady, hMeta3 1046 (by decide), hL])
      (by simp [finalReady, hs3.hbase]) (by simp [finalReady, hs3.gbase]) out3.coefficients
  change execute (quotientProgram code) t4 (finalReady code s3) = some s4 at ex4
  change Halted (quotientProgram code) s4 at stop4
  have hs4 := hb3.transport (fun i hi' => out4.indices i (by omega))
  have e0 := NLAScalarTrialSelector.execute_trans _ 17 t1 initial _ s1 hSetup ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (17+t1) 7 initial s1 _ e0 hBridge1
  have e2 := NLAScalarTrialSelector.execute_trans _ (17+t1+7) t2 initial _ s2 e1 ex2
  have e3 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2) 4 initial s2 _ e2 hBridge2
  have e4 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+4) (11*L+7) initial _ s3 e3 ex3
  have e5 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+4+(11*L+7)) 5 initial s3 _ e4 hBridge3
  have e6 := NLAScalarTrialSelector.execute_trans _ (17+t1+7+t2+4+(11*L+7)+5) t4 initial _ s4 e5 ex4
  refine ⟨_, s4, e6, stop4, ?_, hs4, ?_, ?_, ?_, ?_, by omega⟩
  · simp only [beforeFinalPad_length] at pc4
    omega
  · simpa only [F, Q, truncate_idempotent] using out4.coefficients
  · intro addr hAddr
    have a1 : addr < wb ∨ wb+2*P ≤ addr := by rcases hAddr with h' | h' <;> omega
    have a2 : addr < wb+6*P ∨ wb+6*P+4*P+scratchWords P ≤ addr := by
      rcases hAddr with h' | h' <;> omega
    have a3 : addr < wb+4*P ∨ wb+4*P+2*L ≤ addr := by rcases hAddr with h' | h' <;> omega
    have a4 : addr < wb+2*P ∨ wb+2*P+2*P ≤ addr := by rcases hAddr with h' | h' <;> omega
    exact (out4.memory addr a4).trans ((out3.memory addr a3).trans
      ((mem2 addr a2).trans (out1.memory addr a1)))
  · intro i hi'
    exact (out4.indices i (by omega)).trans
      (((bridge_indices code s3 i hi').2.2.2).trans (hMeta3 i hi'))
  · intro i hi'
    exact (out4.registers i (by omega)).trans ((out3.registers i (by omega)).trans
      ((re2 i hi').trans (out1.registers i (by omega))))

theorem quotientProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (P L wb source : ℕ)
    (hPpos : 0 < P) (hLP : L ≤ P) (hBefore : source+2*L ≤ wb)
    (a h : Polynomial ℂ) (hh : h.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.indices 1024 = P) (hW : initial.indices 1026 = wb)
    (hL : initial.indices 1046 = L) (hSource : initial.indices 1049 = source)
    (hA : ∀ i < L, readComplex initial.memory source i = a.coeff i)
    (hH : ∀ i < P, readComplex initial.memory (wb+2*P) i = h.coeff i) :
    ∃ steps final, execute (embedProgram before (quotientProgram code) after stop) steps initial = some final ∧
      (embedProgram before (quotientProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(129+code.length) ∧
      Workspace P (initial.indices 1025) wb final ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i =
        (truncate L (reflect (L-1) (truncate L a*h))).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ clock P+38*P+11*L+94 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hSpace, hCoeff, hMem, hIx, hReal, hCost⟩ :=
    quotientProgram_correct code scratchWords clock backend P L wb source hPpos hLP hBefore
      a h hh {initial with pc := 0} rfl hP hW hL hSource hA hH
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (quotientProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (quotientProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hCoeff, hMem, hIx, hReal, hCost⟩
  exact ⟨hSpace.capacity, hSpace.precision, hSpace.origin, hSpace.fbase,
    hSpace.gbase, hSpace.hbase, hSpace.rbase, hSpace.scratch⟩

end NLANewtonQuotientMachine

end
