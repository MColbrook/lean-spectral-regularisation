module

public import SpectralRegularisation.Implementation.FastMonicDivisionMachineWork
public import SpectralRegularisation.Implementation.PolynomialNormalizationWork203502Dependency

@[expose] public section

/-! Ordinary nonzero-divisor frontend for the Newton client. Existing
degree discovery, scalar normalization and quotient-rescaling proofs are
reused. The actual multiplication-program premise remains explicit. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAFastPolynomialDivisionMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAComplexPolynomialScale NLAPolynomialNormalization NLANewtonReciprocal
  NLANewtonDivisionAlgebra NLANewtonStepMachine NLAPolynomialPadCopy NLATruncatedReciprocalMachine

def setupCode : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 1060 1041 2 2, .indexAdd 1061 1045 2 3,
  .indexAdd 1062 1040 2 4, .indexAdd 1063 1044 2 5,
  .indexAdd 1064 1047 2 6,
  .indexAdd 0 1045 2 7, .indexAdd 1 1045 2 8,
  .indexAdd 16 1044 2 9, .indexAdd 17 1047 2 10]

def normalizeBridge : Program := [
  .indexAdd 0 1061 2 52, .indexAdd 15 1064 2 53]
def monicBridge : Program := [
  .copy 33 9 103, .indexLiteral 2 0 104,
  .indexAdd 1040 1062 2 105, .indexAdd 1041 1060 2 106,
  .indexAdd 1044 1064 2 107, .indexAdd 1045 16 2 108,
  .indexAdd 3 1061 1061 109, .indexAdd 1047 1064 3 110]
def scaleBridge (code : Program) : Program := [
  .copy 9 33 (755+4*code.length), .indexLiteral 2 0 (756+4*code.length),
  .indexAdd 16 1024 2 (757+4*code.length), .indexAdd 3 1024 1024 (758+4*code.length),
  .indexAdd 15 1026 3 (759+4*code.length)]

def beforeNormalize : Program := setupCode ++ padCopyProgram.map
  (relocateInstruction 10 (.indexLiteral 2 0 51)) ++ normalizeBridge
def beforeMonic : Program := beforeNormalize ++ normalizationProgram.map
  (relocateInstruction 53 (.copy 32 8 102)) ++ monicBridge
def beforeScale (code : Program) : Program := beforeMonic ++
  (NLAFastMonicDivisionMachine.divisionProgram code).map
    (relocateInstruction 110 (.copy 8 32 (754+4*code.length))) ++ scaleBridge code
def divisionProgram (code : Program) : Program := embedProgram (beforeScale code) scaleProgram [] .halt

def afterMonic (code : Program) : Program := scaleBridge code ++ scaleProgram.map
  (relocateInstruction (759+4*code.length) .halt)
def afterNormalize (code : Program) : Program := monicBridge ++
  (NLAFastMonicDivisionMachine.divisionProgram code).map
    (relocateInstruction 110 (.copy 8 32 (754+4*code.length))) ++ afterMonic code
def afterCopy (code : Program) : Program := normalizeBridge ++ normalizationProgram.map
  (relocateInstruction 53 (.copy 32 8 102)) ++ afterNormalize code

theorem setupCode_length : setupCode.length = 10 := by decide
theorem beforeNormalize_length : beforeNormalize.length = 53 := by decide
theorem beforeMonic_length : beforeMonic.length = 110 := by decide
theorem beforeScale_length (code : Program) : (beforeScale code).length = 759+4*code.length := by
  simp [beforeScale, beforeMonic_length, NLAFastMonicDivisionMachine.divisionProgram_length,
    scaleBridge]; omega
theorem divisionProgram_length (code : Program) : (divisionProgram code).length = 784+4*code.length := by
  have hScale : scaleProgram.length = 25 := by decide
  simp [divisionProgram, embedProgram, beforeScale_length, hScale]; omega

theorem program_as_copy (code : Program) : divisionProgram code =
    embedProgram setupCode padCopyProgram (afterCopy code) (.indexLiteral 2 0 51) := by
  simp only [divisionProgram, embedProgram, beforeScale_length, setupCode_length]
  simp [beforeScale, beforeMonic, beforeNormalize, afterCopy, afterNormalize, afterMonic,
    List.append_assoc]
theorem program_as_normalize (code : Program) : divisionProgram code =
    embedProgram beforeNormalize normalizationProgram (afterNormalize code) (.copy 32 8 102) := by
  simp only [divisionProgram, embedProgram, beforeScale_length, beforeNormalize_length]
  simp [beforeScale, beforeMonic, afterNormalize, afterMonic, List.append_assoc]
theorem program_as_monic (code : Program) : divisionProgram code =
    embedProgram beforeMonic (NLAFastMonicDivisionMachine.divisionProgram code)
      (afterMonic code) (.copy 8 32 (754+4*code.length)) := by
  simp only [divisionProgram, embedProgram, beforeScale_length, beforeMonic_length]
  simp [beforeScale, afterMonic, List.append_assoc]

def setupState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1060 (s.indices 1041)
  let ix := Function.update ix 1061 (s.indices 1045)
  let ix := Function.update ix 1062 (s.indices 1040)
  let ix := Function.update ix 1063 (s.indices 1044)
  let ix := Function.update ix 1064 (s.indices 1047)
  let ix := Function.update ix 0 (s.indices 1045)
  let ix := Function.update ix 1 (s.indices 1045)
  let ix := Function.update ix 16 (s.indices 1044)
  {s with pc := 10, indices := Function.update ix 17 (s.indices 1047)}

def normalizeReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1061)
  {s with pc := 53, indices := Function.update ix 15 (s.indices 1064)}

def monicReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1040 (s.indices 1062)
  let ix := Function.update ix 1041 (s.indices 1060)
  let ix := Function.update ix 1044 (s.indices 1064)
  let ix := Function.update ix 1045 (s.indices 16)
  let ix := Function.update ix 3 (s.indices 1061+s.indices 1061)
  {s with
    pc := 110
    indices := Function.update ix 1047 (s.indices 1064+(s.indices 1061+s.indices 1061))
    registers := Function.update (Function.update s.registers 32 (s.registers 8)) 33 (s.registers 9)}

def scaleReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 16 (s.indices 1024)
  let ix := Function.update ix 3 (s.indices 1024+s.indices 1024)
  {s with
    pc := 759+4*code.length
    indices := Function.update ix 15 (s.indices 1026+(s.indices 1024+s.indices 1024))
    registers := Function.update (Function.update s.registers 8 (s.registers 32)) 9 (s.registers 33)}

theorem setup_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (divisionProgram code) 10 s = some (setupState s) := by
  have hGet : ∀ i : Fin 10, (divisionProgram code)[i.val]? = setupCode[i.val]? := by
    rw [program_as_copy code]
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
  norm_num [setupCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp [execute, step, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpc, setupState]

theorem normalize_bridge_execute (code : Program) (s : MachineState)
    (hStop : (divisionProgram code)[s.pc]? = some (.indexLiteral 2 0 51)) :
    execute (divisionProgram code) 3 s = some (normalizeReady s) := by
  have hAfter (j : ℕ) := after_instruction setupCode padCopyProgram
    (afterCopy code) (.indexLiteral 2 0 51) j
  rw [← program_as_copy code] at hAfter
  simp only [setupCode_length, padCopyProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  norm_num [afterCopy, normalizeBridge] at h0 h1
  simp [execute, step, hStop, h0, h1, normalizeReady]

theorem monic_bridge_execute (code : Program) (s : MachineState)
    (hStop : (divisionProgram code)[s.pc]? = some (.copy 32 8 102)) :
    execute (divisionProgram code) 9 s = some (monicReady s) := by
  have hAfter (j : ℕ) := after_instruction beforeNormalize normalizationProgram
    (afterNormalize code) (.copy 32 8 102) j
  rw [← program_as_normalize code] at hAfter
  simp only [beforeNormalize_length, normalizationProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  have h4 := hAfter 4
  have h5 := hAfter 5
  have h6 := hAfter 6
  have h7 := hAfter 7
  norm_num [afterNormalize, monicBridge] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [execute, step, hStop, h0, h1, h2, h3, h4, h5, h6, h7, monicReady]

theorem scale_bridge_execute (code : Program) (s : MachineState)
    (hStop : (divisionProgram code)[s.pc]? = some (.copy 8 32 (754+4*code.length))) :
    execute (divisionProgram code) 6 s = some (scaleReady code s) := by
  have hAfter (j : ℕ) := after_instruction beforeMonic (NLAFastMonicDivisionMachine.divisionProgram code)
    (afterMonic code) (.copy 8 32 (754+4*code.length)) j
  rw [← program_as_monic code] at hAfter
  simp only [beforeMonic_length, NLAFastMonicDivisionMachine.divisionProgram_length] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  have h4 := hAfter 4
  simp only [afterMonic, scaleBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3 h4
  have e (j : ℕ) : 110+(644+4*code.length)+j = 754+j+4*code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  rw [e 4] at h4
  simp [execute, step, hStop, h0, h1, h2, h3, h4, scaleReady]

structure SavedInputs (N Uq psrc qsrc B : ℕ) (s : MachineState) : Prop where
  dividendCount : s.indices 1060 = N
  divisorCount : s.indices 1061 = Uq
  dividendSource : s.indices 1062 = psrc
  divisorSource : s.indices 1063 = qsrc
  workspace : s.indices 1064 = B

theorem SavedInputs.transport {N Uq psrc qsrc B : ℕ} {s s' : MachineState}
    (h : SavedInputs N Uq psrc qsrc B s)
    (hf : ∀ i, 1060 ≤ i → s'.indices i = s.indices i) : SavedInputs N Uq psrc qsrc B s' :=
  ⟨(hf _ (by decide)).trans h.dividendCount, (hf _ (by decide)).trans h.divisorCount,
   (hf _ (by decide)).trans h.dividendSource, (hf _ (by decide)).trans h.divisorSource,
   (hf _ (by decide)).trans h.workspace⟩

theorem setup_saved (N Uq psrc qsrc B : ℕ) (s : MachineState)
    (hN : s.indices 1041 = N) (hUq : s.indices 1045 = Uq)
    (hP : s.indices 1040 = psrc) (hQ : s.indices 1044 = qsrc) (hB : s.indices 1047 = B) :
    SavedInputs N Uq psrc qsrc B (setupState s) := by
  constructor <;> simp [setupState, hN, hUq, hP, hQ, hB]

theorem bridge_saved (code : Program) {N Uq psrc qsrc B : ℕ} {s : MachineState}
    (h : SavedInputs N Uq psrc qsrc B s) :
    SavedInputs N Uq psrc qsrc B (normalizeReady s) ∧
    SavedInputs N Uq psrc qsrc B (monicReady s) ∧
    SavedInputs N Uq psrc qsrc B (scaleReady code s) := by
  refine ⟨h.transport ?_, h.transport ?_, h.transport ?_⟩
  · intro i hi
    simp [normalizeReady, Function.update_of_ne (by omega : i ≠ 15),
      Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]
  · intro i hi
    simp [monicReady, Function.update_of_ne (by omega : i ≠ 1047),
      Function.update_of_ne (by omega : i ≠ 3), Function.update_of_ne (by omega : i ≠ 1045),
      Function.update_of_ne (by omega : i ≠ 1044), Function.update_of_ne (by omega : i ≠ 1041),
      Function.update_of_ne (by omega : i ≠ 1040), Function.update_of_ne (by omega : i ≠ 2)]
  · intro i hi
    simp [scaleReady, Function.update_of_ne (by omega : i ≠ 15),
      Function.update_of_ne (by omega : i ≠ 3), Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 2)]

theorem bridge_indices (code : Program) (s : MachineState) (i : ℕ) (hi : 1065 ≤ i) :
    (setupState s).indices i = s.indices i ∧
    (normalizeReady s).indices i = s.indices i ∧
    (monicReady s).indices i = s.indices i ∧
    (scaleReady code s).indices i = s.indices i := by
  simp [setupState, normalizeReady, monicReady, scaleReady,
    Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 3),
    Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1060),
    Function.update_of_ne (by omega : i ≠ 1061), Function.update_of_ne (by omega : i ≠ 1062),
    Function.update_of_ne (by omega : i ≠ 1063), Function.update_of_ne (by omega : i ≠ 1064),
    Function.update_of_ne (by omega : i ≠ 1040), Function.update_of_ne (by omega : i ≠ 1041),
    Function.update_of_ne (by omega : i ≠ 1044), Function.update_of_ne (by omega : i ≠ 1045),
    Function.update_of_ne (by omega : i ≠ 1047)]

theorem bridge_registers (code : Program) (s : MachineState) (i : ℕ) (hi : 34 ≤ i) :
    (monicReady s).registers i = s.registers i ∧ (scaleReady code s).registers i = s.registers i := by
  simp [monicReady, scaleReady, Function.update_of_ne (by omega : i ≠ 32),
    Function.update_of_ne (by omega : i ≠ 33), Function.update_of_ne (by omega : i ≠ 8),
    Function.update_of_ne (by omega : i ≠ 9)]

/-- The nonzero divisor is copied and normalized by executed instructions.
The genuine field-polynomial quotient is rescaled by the actually computed
leading coefficient; neither a monic input nor an inverse table is supplied. -/
theorem divisionProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : q.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPBase : initial.indices 1040 = psrc) (hQBase : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = q.coeff i) :
    let g := scaledPolynomial q q.leadingCoeff
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let C := B+2*Uq
    let wb := C+2*M+2*N
    ∃ steps final, execute (divisionProgram code) steps initial = some final ∧
      Halted (divisionProgram code) final ∧ final.pc = 783+4*code.length ∧
      SavedInputs N Uq psrc qsrc B final ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      M ≤ Uq ∧ M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p/q).coeff i) ∧
      (∀ i < N, readComplex final.memory (C+2*M) i = (p%q).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1065 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock P+48*P+102)+2*clock P+113*P+52*N+11*L+23*M+49*Uq+3*K+446 := by
  let g := scaledPolynomial q q.leadingCoeff
  let M := g.natDegree+1
  let L := N-g.natDegree
  let P := workCapacity M L
  let K := Nat.clog 2 (max M L)
  let C := B+2*Uq
  let rp := C+2*M
  let wb := rp+2*N
  have hLC : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hgn : g.natDegree = q.natDegree := by
    exact natDegree_C_mul (inv_ne_zero hLC)
  have hSetup := setup_execute code initial hpc
  have hSaved0 := setup_saved N Uq psrc qsrc B initial hN hUq hPBase hQBase hB
  obtain ⟨t1, s1, ex1, stop1, pc1, out1, cost1⟩ :=
    padCopyProgram_in_caller setupCode (afterCopy code) (.indexLiteral 2 0 51)
      Uq Uq qsrc B q (by omega) (Or.inr (Or.inr hQBefore)) (setupState initial)
      (by simp [setupState, setupCode_length])
      (by simp [setupState, hUq]) (by simp [setupState, hUq])
      (by simp [setupState, hQBase]) (by simp [setupState, hB]) hQWords
  rw [← program_as_copy code] at ex1 stop1
  have saved1 := hSaved0.transport (fun i hi => out1.indices i (by omega))
  have jump1 := normalize_bridge_execute code s1 stop1
  have hQCopy : ∀ i < Uq, readComplex s1.memory B i = q.coeff i := by
    simpa only [truncate_eq_self Uq q hDegree] using out1.coefficients
  obtain ⟨t2, s2, ex2, stop2, pc2, out2, cost2⟩ :=
    normalizationProgram_in_caller beforeNormalize (afterNormalize code) (.copy 32 8 102)
      Uq B q (normalizeReady s1) (by simp [normalizeReady, beforeNormalize_length])
      (by simp [normalizeReady, saved1.divisorCount])
      (by simp [normalizeReady, saved1.workspace]) hDegree hQCopy
  rw [← program_as_normalize code] at ex2 stop2
  have saved2 := ((bridge_saved code saved1).1).transport
    (fun i hi => out2.indices i (by omega) (by omega))
  have hCount2 : s2.indices 16 = M := by simpa [hq, M, hgn] using out2.count
  have hMLe : M ≤ Uq := by simpa only [hCount2] using out2.count_le
  have hMonic : g.Monic := out2.monic hq
  have hGSupport : g.degree < (M : WithBot ℕ) := by simpa only [hCount2] using out2.support
  have hGWords : ∀ i < M, readComplex s2.memory B i = g.coeff i := by
    simpa only [hCount2] using out2.coefficients
  have hNormMem := out2.memory
  rw [hCount2] at hNormMem
  have hPNow : ∀ i < N, readComplex s2.memory psrc i = p.coeff i := by
    intro i hi
    exact (prefix_frame N psrc B (2*M) (Or.inl hPBefore) hNormMem i hi).trans
      ((prefix_frame N psrc B (2*Uq) (Or.inl hPBefore) out1.memory i hi).trans (hPWords i hi))
  have jump2 := monic_bridge_execute code s2 stop2
  obtain ⟨t3, s3, ex3, stop3, pc3, capacity3, origin3, degree3, count3,
      m3, l3, pos3, size3, quotient3, remainder3, mem3, ix3, re3, cost3⟩ :=
    NLAFastMonicDivisionMachine.divisionProgram_in_caller beforeMonic (afterMonic code)
      (.copy 8 32 (754+4*code.length)) code scratchWords clock backend
      N M psrc B C (by dsimp [C]; omega) (by dsimp [C]; omega)
      p g hMonic hp hGSupport (monicReady s2) (by simp [monicReady, beforeMonic_length])
      (by simp [monicReady, saved2.dividendCount]) (by simp [monicReady, hCount2])
      (by simp [monicReady, saved2.dividendSource]) (by simp [monicReady, saved2.workspace])
      (by simp [monicReady, saved2.workspace, saved2.divisorCount, C]; omega) hPNow hGWords
  rw [← program_as_monic code] at ex3 stop3
  have saved3 := ((bridge_saved code saved2).2.1).transport (fun i hi => ix3 i (by omega))
  have jump3 := scale_bridge_execute code s3 stop3
  have hRealLC : leadingValue (scaleReady code s3) = q.leadingCoeff := by
    have h32 := re3 32 (by decide)
    have h33 := re3 33 (by decide)
    apply Complex.ext
    · simpa [leadingValue, scaleReady, monicReady] using
        h32.trans (congrArg Complex.re out2.leading)
    · simpa [leadingValue, scaleReady, monicReady] using
        h33.trans (congrArg Complex.im out2.leading)
  have hQuotSupport : (p /ₘ g).degree < (P : WithBot ℕ) :=
    (NLANewtonQuotientMachine.quotient_support_all N p g hMonic hp).trans_le (by exact_mod_cast l3)
  obtain ⟨final, ex4, stop4, pc4, outCount, outPointer, outCounter, outLeading,
      quotient4, support4, recovery4, mem4, ix4, re4, oldCount, oldDegree⟩ :=
    scaleProgram_in_caller (beforeScale code) [] .halt P (wb+2*P) (p /ₘ g) q.leadingCoeff
      (scaleReady code s3) (by simp [scaleReady, beforeScale_length])
      (by simp [scaleReady, origin3, capacity3, wb, rp, M, L, P, C]; omega)
      (by simp [scaleReady, capacity3, P, M, L]) hRealLC (Or.inr hLC) hQuotSupport quotient3
  change execute (divisionProgram code) (18*P+7) (scaleReady code s3) = some final at ex4
  change Halted (divisionProgram code) final at stop4
  have saved4 := ((bridge_saved code saved3).2.2).transport (fun i hi => ix4 i (by omega))
  have hDiv : p/q = scaledPolynomial (p /ₘ g) q.leadingCoeff := by
    simpa only [g, scaledPolynomial, mul_comm q (Polynomial.C q.leadingCoeff⁻¹)] using (div_def (p := p) (q := q))
  have hMod : p%q = p %ₘ g := by
    simpa only [g, scaledPolynomial, mul_comm q (Polynomial.C q.leadingCoeff⁻¹)] using (mod_def (p := p) (q := q))
  have e0 := NLAScalarTrialSelector.execute_trans _ 10 t1 initial _ s1 hSetup ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (10+t1) 3 initial s1 _ e0 jump1
  have e2 := NLAScalarTrialSelector.execute_trans _ (10+t1+3) t2 initial _ s2 e1 ex2
  have e3 := NLAScalarTrialSelector.execute_trans _ (10+t1+3+t2) 9 initial s2 _ e2 jump2
  have e4 := NLAScalarTrialSelector.execute_trans _ (10+t1+3+t2+9) t3 initial _ s3 e3 ex3
  have e5 := NLAScalarTrialSelector.execute_trans _ (10+t1+3+t2+9+t3) 6 initial s3 _ e4 jump3
  have e6 := NLAScalarTrialSelector.execute_trans _ (10+t1+3+t2+9+t3+6) (18*P+7) initial _ final e5 ex4
  refine ⟨_, final, e6, stop4, ?_, saved4, ?_, ?_, hMLe, m3, l3, pos3, size3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [beforeScale_length] at pc4
    omega
  · exact (ix4 1024 (by decide)).trans (by simpa [scaleReady] using capacity3)
  · exact (ix4 1026 (by decide)).trans (by simpa [scaleReady] using origin3)
  · simpa only [hDiv] using quotient4
  · intro i hi
    have hKeep := prefix_frame N rp (wb+2*P) (2*P) (Or.inl (by dsimp [wb]; omega)) mem4 i hi
    exact hKeep.trans (by simpa only [hMod, scaleReady, rp, M] using remainder3 i hi)
  · intro addr hAddr
    change addr < B ∨ wb+10*P+scratchWords P ≤ addr at hAddr
    have hBC : B ≤ C := by dsimp only [C]; omega
    have hCW : C ≤ wb := by dsimp only [wb, rp]; omega
    have ha4 : addr < wb+2*P ∨ wb+2*P+2*P ≤ addr := by rcases hAddr with h | h <;> omega
    have ha3 : addr < C ∨ wb+10*P+scratchWords P ≤ addr := by rcases hAddr with h | h <;> omega
    have ha2 : addr < B ∨ B+2*M ≤ addr := by rcases hAddr with h | h <;> omega
    have ha1 : addr < B ∨ B+2*Uq ≤ addr := by
      change addr < B ∨ C ≤ addr
      rcases hAddr with h | h <;> omega
    exact (mem4 addr ha4).trans ((mem3 addr ha3).trans ((hNormMem addr ha2).trans (out1.memory addr ha1)))
  · intro i hi
    exact (ix4 i (by omega)).trans (((bridge_indices code s3 i hi).2.2.2).trans
      ((ix3 i (by omega)).trans (((bridge_indices code s2 i hi).2.2.1).trans
      ((out2.indices i (by omega) (by omega)).trans (((bridge_indices code s1 i hi).2.1).trans
      ((out1.indices i (by omega)).trans (bridge_indices code initial i hi).1))))))
  · intro i hi
    exact (re4 i (by omega)).trans (((bridge_registers code s3 i hi).2).trans
      ((re3 i (by omega)).trans (((bridge_registers code s2 i hi).1).trans
      ((out2.registers i (by omega)).trans (out1.registers i (by omega))))))
  · change 10+t1+3+t2+9+t3+6+(18*P+7) ≤
      K*(2*clock P+48*P+102)+2*clock P+113*P+52*N+11*L+23*M+49*Uq+3*K+446
    change t3 ≤ K*(2*clock P+48*P+102)+2*clock P+95*P+52*N+11*L+23*M+3*K+366 at cost3
    omega

theorem divisionProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p q : Polynomial ℂ) (hq : q ≠ 0)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : q.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPBase : initial.indices 1040 = psrc) (hQBase : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = q.coeff i) :
    let g := scaledPolynomial q q.leadingCoeff
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let C := B+2*Uq
    let wb := C+2*M+2*N
    ∃ steps final, execute (embedProgram before (divisionProgram code) after stop) steps initial = some final ∧
      (embedProgram before (divisionProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(783+4*code.length) ∧ SavedInputs N Uq psrc qsrc B final ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      M ≤ Uq ∧ M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p/q).coeff i) ∧
      (∀ i < N, readComplex final.memory (C+2*M) i = (p%q).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1065 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock P+48*P+102)+2*clock P+113*P+52*N+11*L+23*M+49*Uq+3*K+446 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hSaved, hP, hW, hMUq, hMP, hLP, hPos, hSize,
      hQ, hR, hMem, hIx, hReal, hCost⟩ :=
    divisionProgram_correct code scratchWords clock backend N Uq psrc qsrc B hPBefore hQBefore
      p q hq hp hDegree {initial with pc := 0} rfl hN hUq hPBase hQBase hB hPWords hQWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (divisionProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (divisionProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hP, hW, hMUq, hMP, hLP, hPos, hSize,
    hQ, hR, hMem, hIx, hReal, hCost⟩
  exact ⟨hSaved.dividendCount, hSaved.divisorCount, hSaved.dividendSource,
    hSaved.divisorSource, hSaved.workspace⟩

theorem client_clock_capacity_bound (N Uq M P K L : ℕ) (clock : ℕ → ℕ)
    (hN : N ≤ 2*P-1) (hM : M ≤ P) (hL : L ≤ P) :
    K*(2*clock P+48*P+102)+2*clock P+113*P+52*N+11*L+23*M+49*Uq+3*K+446 ≤
      K*(2*clock P+48*P+102)+2*clock P+251*P+49*Uq+3*K+446 := by
  omega

end NLAFastPolynomialDivisionMachine

end
