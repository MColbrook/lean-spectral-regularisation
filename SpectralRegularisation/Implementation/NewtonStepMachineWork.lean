module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.NewtonCorrectionMachineWork203502Dependency
public import SpectralRegularisation.Implementation.NewtonDivisionAlgebraWork

@[expose] public section

/-! A genuine linked Newton client. Its multiplication backend is an explicit
program with a quantified instruction-trace contract; no polynomial-value
oracle or completed fast-backend claim is introduced. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonStepMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLANewtonDivisionAlgebra NLAPolynomialPadCopy NLANewtonCorrectionMachine Polynomial

/-- Contract expected of the still separately developed product program.
The output has the ordinary 2P-1 coefficient count. Scratch begins four P
real words after the output base; both input buffers are preserved. -/
structure ProductBackend (code : Program) (scratchWords clock : ℕ → ℕ) : Prop where
  nonempty : 0 < code.length
  run : ∀ (before after : Program) (stop : Instruction) (P a b out : ℕ)
    (p q : Polynomial ℂ) (s : MachineState), 0 < P →
    p.degree < (P : WithBot ℕ) → q.degree < (P : WithBot ℕ) →
    (a+2*P ≤ out ∨ out+4*P+scratchWords P ≤ a) →
    (b+2*P ≤ out ∨ out+4*P+scratchWords P ≤ b) →
    s.pc = before.length → s.indices 0 = P → s.indices 1 = P →
    s.indices 15 = a → s.indices 16 = b → s.indices 17 = out →
    s.indices 18 = out+4*P →
    (∀ i < P, readComplex s.memory a i = p.coeff i) →
    (∀ i < P, readComplex s.memory b i = q.coeff i) →
    ∃ t final, execute (embedProgram before code after stop) t s = some final ∧
      (embedProgram before code after stop)[final.pc]? = some stop ∧
      final.pc = before.length+code.length-1 ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (p*q).coeff i) ∧
      (∀ addr, addr < out ∨ out+4*P+scratchWords P ≤ addr → final.memory addr = s.memory addr) ∧
      (∀ i, 1024 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = s.registers i) ∧ t ≤ clock P

def initialCode : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 1030 1026 2 2,
  .indexAdd 3 1024 1024 3,
  .indexAdd 1031 1030 3 4,
  .indexAdd 1032 1031 3 5,
  .indexAdd 1033 1032 3 6,
  .indexAdd 4 3 3 7,
  .indexAdd 1034 1033 4 8,
  .indexAdd 0 1024 2 9,
  .indexAdd 1 1024 2 10,
  .indexAdd 15 1030 2 11,
  .indexAdd 16 1031 2 12,
  .indexAdd 17 1033 2 13,
  .indexAdd 18 1034 2 14]

def correctionOffset (code : Program) : ℕ := 16+code.length
def firstCopyOffset (code : Program) : ℕ := 41+code.length
def secondProductOffset (code : Program) : ℕ := 88+code.length
def secondCopyOffset (code : Program) : ℕ := 92+2*code.length

def correctionBridge (code : Program) : Program := [
  .indexAdd 0 1025 1025 (15+code.length),
  .indexAdd 15 1033 2 (correctionOffset code)]

def firstCopyBridge (code : Program) : Program := [
  .indexAdd 0 1024 2 (38+code.length),
  .indexAdd 1 1025 1025 (39+code.length),
  .indexAdd 16 1033 2 (40+code.length),
  .indexAdd 17 1032 2 (firstCopyOffset code)]

def secondProductBridge (code : Program) : Program := [
  .indexAdd 0 1024 2 (83+code.length),
  .indexAdd 1 1024 2 (84+code.length),
  .indexAdd 15 1031 2 (85+code.length),
  .indexAdd 16 1032 2 (86+code.length),
  .indexAdd 17 1033 2 (87+code.length),
  .indexAdd 18 1034 2 (secondProductOffset code)]

def secondCopyBridge (code : Program) : Program := [
  .indexAdd 0 1024 2 (89+2*code.length),
  .indexAdd 1 1025 1025 (90+2*code.length),
  .indexAdd 16 1033 2 (91+2*code.length),
  .indexAdd 17 1031 2 (secondCopyOffset code)]

def finalCode (code : Program) : Program := [
  .indexAdd 1025 1025 1025 (134+2*code.length), .halt]

def afterSecondCopy (code : Program) : Program := finalCode code
def beforeSecondCopy (code : Program) : Program :=
  initialCode ++ code.map (relocateInstruction 14 (.indexLiteral 2 0 (14+code.length))) ++
  correctionBridge code ++ correctionProgram.map
    (relocateInstruction (correctionOffset code) (.indexLiteral 2 0 (37+code.length))) ++
  firstCopyBridge code ++ padCopyProgram.map
    (relocateInstruction (firstCopyOffset code) (.indexLiteral 2 0 (82+code.length))) ++
  secondProductBridge code ++ code.map
    (relocateInstruction (secondProductOffset code) (.indexLiteral 2 0 (88+2*code.length))) ++
  secondCopyBridge code

def newtonProgram (code : Program) : Program := embedProgram (beforeSecondCopy code)
  padCopyProgram (afterSecondCopy code) (.indexLiteral 2 0 (133+2*code.length))

def beforeFirstProduct : Program := initialCode
def afterFirstProduct (code : Program) : Program := correctionBridge code ++
  correctionProgram.map (relocateInstruction (correctionOffset code) (.indexLiteral 2 0 (37+code.length))) ++
  firstCopyBridge code ++ padCopyProgram.map
    (relocateInstruction (firstCopyOffset code) (.indexLiteral 2 0 (82+code.length))) ++
  secondProductBridge code ++ code.map
    (relocateInstruction (secondProductOffset code) (.indexLiteral 2 0 (88+2*code.length))) ++
  secondCopyBridge code ++ padCopyProgram.map
    (relocateInstruction (secondCopyOffset code) (.indexLiteral 2 0 (133+2*code.length))) ++ finalCode code

def beforeCorrection (code : Program) : Program := initialCode ++
  code.map (relocateInstruction 14 (.indexLiteral 2 0 (14+code.length))) ++ correctionBridge code
def afterCorrection (code : Program) : Program := firstCopyBridge code ++
  padCopyProgram.map (relocateInstruction (firstCopyOffset code) (.indexLiteral 2 0 (82+code.length))) ++
  secondProductBridge code ++ code.map
    (relocateInstruction (secondProductOffset code) (.indexLiteral 2 0 (88+2*code.length))) ++
  secondCopyBridge code ++ padCopyProgram.map
    (relocateInstruction (secondCopyOffset code) (.indexLiteral 2 0 (133+2*code.length))) ++ finalCode code

def beforeFirstCopy (code : Program) : Program := beforeCorrection code ++
  correctionProgram.map (relocateInstruction (correctionOffset code) (.indexLiteral 2 0 (37+code.length))) ++
  firstCopyBridge code
def afterFirstCopy (code : Program) : Program := secondProductBridge code ++
  code.map (relocateInstruction (secondProductOffset code) (.indexLiteral 2 0 (88+2*code.length))) ++
  secondCopyBridge code ++ padCopyProgram.map
    (relocateInstruction (secondCopyOffset code) (.indexLiteral 2 0 (133+2*code.length))) ++ finalCode code

def beforeSecondProduct (code : Program) : Program := beforeFirstCopy code ++
  padCopyProgram.map (relocateInstruction (firstCopyOffset code) (.indexLiteral 2 0 (82+code.length))) ++
  secondProductBridge code
def afterSecondProduct (code : Program) : Program := secondCopyBridge code ++
  padCopyProgram.map (relocateInstruction (secondCopyOffset code) (.indexLiteral 2 0 (133+2*code.length))) ++
  finalCode code

theorem initialCode_length : initialCode.length = 14 := by decide
theorem beforeCorrection_length (code : Program) : (beforeCorrection code).length = correctionOffset code := by
  simp [beforeCorrection, initialCode_length, correctionBridge, correctionOffset]; omega
theorem beforeFirstCopy_length (code : Program) : (beforeFirstCopy code).length = firstCopyOffset code := by
  simp [beforeFirstCopy, beforeCorrection_length, correctionProgram_length, firstCopyBridge,
    correctionOffset, firstCopyOffset]; omega
theorem beforeSecondProduct_length (code : Program) :
    (beforeSecondProduct code).length = secondProductOffset code := by
  simp [beforeSecondProduct, beforeFirstCopy_length, padCopyProgram_length, secondProductBridge,
    firstCopyOffset, secondProductOffset]; omega
theorem beforeSecondCopy_length (code : Program) : (beforeSecondCopy code).length = secondCopyOffset code := by
  simp [beforeSecondCopy, initialCode_length, correctionProgram_length, padCopyProgram_length,
    correctionBridge, firstCopyBridge, secondProductBridge, secondCopyBridge, secondCopyOffset]; omega
theorem newtonProgram_length (code : Program) : (newtonProgram code).length = 135+2*code.length := by
  simp only [newtonProgram, embedProgram, List.length_append, List.length_map, beforeSecondCopy_length]
  simp [afterSecondCopy, finalCode,
    padCopyProgram_length, secondCopyOffset]; omega

theorem program_as_firstProduct (code : Program) : newtonProgram code =
    embedProgram beforeFirstProduct code (afterFirstProduct code) (.indexLiteral 2 0 (14+code.length)) := by
  simp only [newtonProgram, embedProgram, beforeSecondCopy_length, beforeFirstProduct, initialCode_length]
  simp [afterFirstProduct, beforeSecondCopy,
    afterSecondCopy, finalCode, secondCopyOffset,
    List.append_assoc]
theorem program_as_correction (code : Program) : newtonProgram code =
    embedProgram (beforeCorrection code) correctionProgram (afterCorrection code)
      (.indexLiteral 2 0 (37+code.length)) := by
  simp only [newtonProgram, embedProgram, beforeSecondCopy_length, beforeCorrection_length]
  simp [beforeCorrection, afterCorrection, beforeSecondCopy,
    afterSecondCopy, finalCode,
    secondCopyOffset, List.append_assoc]
theorem program_as_firstCopy (code : Program) : newtonProgram code =
    embedProgram (beforeFirstCopy code) padCopyProgram (afterFirstCopy code)
      (.indexLiteral 2 0 (82+code.length)) := by
  simp only [newtonProgram, embedProgram, beforeSecondCopy_length, beforeFirstCopy_length]
  simp [beforeFirstCopy, beforeCorrection, afterFirstCopy, beforeSecondCopy,
    afterSecondCopy, finalCode, firstCopyOffset,
    secondCopyOffset, List.append_assoc]
theorem program_as_secondProduct (code : Program) : newtonProgram code =
    embedProgram (beforeSecondProduct code) code (afterSecondProduct code)
      (.indexLiteral 2 0 (88+2*code.length)) := by
  simp only [newtonProgram, embedProgram, beforeSecondCopy_length, beforeSecondProduct_length]
  simp [beforeSecondProduct, beforeFirstCopy, beforeCorrection,
    afterSecondProduct, beforeSecondCopy, afterSecondCopy, finalCode,
    secondProductOffset, secondCopyOffset, List.append_assoc]

theorem truncated_correction_step (n : ℕ) (f g : Polynomial ℂ) :
    truncate (2*n) (g * truncate (2*n) (2-f*g)) = newtonStep f n g := by
  rw [mul_comm g, ← truncate_product_left]
  simp only [newtonStep, mul_comm (2-f*g) g]

theorem after_instruction (before p after : Program) (stop : Instruction) (j : ℕ) :
    (embedProgram before p after stop)[before.length+p.length+j]? = after[j]? := by
  simp [embedProgram, List.getElem?_append, Nat.add_assoc]

def initialState (s : MachineState) : MachineState :=
  let P := s.indices 1024
  let wb := s.indices 1026
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1030 wb
  let ix := Function.update ix 3 (P+P)
  let ix := Function.update ix 1031 (wb+(P+P))
  let ix := Function.update ix 1032 (wb+(P+P)+(P+P))
  let ix := Function.update ix 1033 (wb+(P+P)+(P+P)+(P+P))
  let ix := Function.update ix 4 ((P+P)+(P+P))
  let ix := Function.update ix 1034 (wb+(P+P)+(P+P)+(P+P)+((P+P)+(P+P)))
  let ix := Function.update ix 0 P
  let ix := Function.update ix 1 P
  let ix := Function.update ix 15 wb
  let ix := Function.update ix 16 (wb+(P+P))
  let ix := Function.update ix 17 (wb+(P+P)+(P+P)+(P+P))
  {s with pc := 14, indices := Function.update ix 18 (wb+(P+P)+(P+P)+(P+P)+((P+P)+(P+P)))}

theorem initial_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (newtonProgram code) 14 s = some (initialState s) := by
  rw [program_as_firstProduct code]
  simp [execute, step, embedProgram, beforeFirstProduct, initialCode, hpc,
    initialState]

def correctionReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (2*s.indices 1025)
  {s with pc := correctionOffset code, indices := Function.update ix 15 (s.indices 1033)}

theorem correction_bridge_execute (code : Program) (s : MachineState)
    (hStop : (newtonProgram code)[s.pc]? = some (.indexLiteral 2 0 (14+code.length))) :
    execute (newtonProgram code) 3 s = some (correctionReady code s) := by
  have hAfter0 := after_instruction beforeFirstProduct code (afterFirstProduct code)
    (.indexLiteral 2 0 (14+code.length)) 0
  have hAfter1 := after_instruction beforeFirstProduct code (afterFirstProduct code)
    (.indexLiteral 2 0 (14+code.length)) 1
  rw [← program_as_firstProduct code] at hAfter0 hAfter1
  simp only [beforeFirstProduct, initialCode_length, Nat.add_zero] at hAfter0 hAfter1
  simp only [afterFirstProduct, correctionBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at hAfter0 hAfter1
  have he : 14+code.length+1 = 15+code.length := by omega
  rw [he] at hAfter1
  simp [execute, step, hStop, hAfter0, hAfter1, correctionReady,
    Nat.two_mul, correctionOffset]

def copyReady (code : Program) (destinationIndex : ℕ) (pc : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1024)
  let ix := Function.update ix 1 (2*s.indices 1025)
  let ix := Function.update ix 16 (s.indices 1033)
  {s with pc := pc, indices := Function.update ix 17 (s.indices destinationIndex)}

theorem first_copy_bridge_execute (code : Program) (s : MachineState)
    (hStop : (newtonProgram code)[s.pc]? = some (.indexLiteral 2 0 (37+code.length))) :
    execute (newtonProgram code) 5 s = some (copyReady code 1032 (firstCopyOffset code) s) := by
  have hAfter (j : ℕ) := after_instruction (beforeCorrection code) correctionProgram
    (afterCorrection code) (.indexLiteral 2 0 (37+code.length)) j
  rw [← program_as_correction code] at hAfter
  simp only [beforeCorrection_length, correctionProgram_length, correctionOffset] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  simp only [afterCorrection, firstCopyBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
  have e0 : 16+code.length+21+0 = 37+code.length := by omega
  have e1 : 16+code.length+21+1 = 38+code.length := by omega
  have e2 : 16+code.length+21+2 = 39+code.length := by omega
  have e3 : 16+code.length+21+3 = 40+code.length := by omega
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  simp [execute, step, hStop, h0, h1, h2, h3, copyReady]
  <;> simp only [Nat.two_mul]

def productReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1024)
  let ix := Function.update ix 1 (s.indices 1024)
  let ix := Function.update ix 15 (s.indices 1031)
  let ix := Function.update ix 16 (s.indices 1032)
  let ix := Function.update ix 17 (s.indices 1033)
  {s with pc := secondProductOffset code, indices := Function.update ix 18 (s.indices 1034)}

theorem second_product_bridge_execute (code : Program) (s : MachineState)
    (hStop : (newtonProgram code)[s.pc]? = some (.indexLiteral 2 0 (82+code.length))) :
    execute (newtonProgram code) 7 s = some (productReady code s) := by
  have hAfter (j : ℕ) := after_instruction (beforeFirstCopy code) padCopyProgram
    (afterFirstCopy code) (.indexLiteral 2 0 (82+code.length)) j
  rw [← program_as_firstCopy code] at hAfter
  simp only [beforeFirstCopy_length, padCopyProgram_length, firstCopyOffset] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  have h4 := hAfter 4
  have h5 := hAfter 5
  simp only [afterFirstCopy, secondProductBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3 h4 h5
  have e (j : ℕ) : 41+code.length+41+j = 82+j+code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  rw [e 4] at h4
  rw [e 5] at h5
  simp [execute, step, hStop, h0, h1, h2, h3, h4, h5, productReady, Nat.two_mul]

theorem second_copy_bridge_execute (code : Program) (s : MachineState)
    (hStop : (newtonProgram code)[s.pc]? = some (.indexLiteral 2 0 (88+2*code.length))) :
    execute (newtonProgram code) 5 s = some (copyReady code 1031 (secondCopyOffset code) s) := by
  have hAfter (j : ℕ) := after_instruction (beforeSecondProduct code) code
    (afterSecondProduct code) (.indexLiteral 2 0 (88+2*code.length)) j
  rw [← program_as_secondProduct code] at hAfter
  simp only [beforeSecondProduct_length, secondProductOffset] at hAfter
  have h0 := hAfter 0
  have h1 := hAfter 1
  have h2 := hAfter 2
  have h3 := hAfter 3
  simp only [afterSecondProduct, secondCopyBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
  have e (j : ℕ) : 88+code.length+code.length+j = 88+j+2*code.length := by omega
  rw [e 0] at h0
  rw [e 1] at h1
  rw [e 2] at h2
  rw [e 3] at h3
  simp [execute, step, hStop, h0, h1, h2, h3, copyReady]
  <;> simp only [Nat.two_mul]

def finishState (code : Program) (s : MachineState) : MachineState :=
  {s with
    pc := 134+2*code.length
    indices := Function.update (Function.update s.indices 2 0) 1025 (2*s.indices 1025)}

theorem finish_execute (code : Program) (s : MachineState)
    (hStop : (newtonProgram code)[s.pc]? = some (.indexLiteral 2 0 (133+2*code.length))) :
    execute (newtonProgram code) 2 s = some (finishState code s) := by
  have hAfter := after_instruction (beforeSecondCopy code) padCopyProgram (afterSecondCopy code)
    (.indexLiteral 2 0 (133+2*code.length)) 0
  change (newtonProgram code)[(beforeSecondCopy code).length+padCopyProgram.length+0]? = _ at hAfter
  simp only [beforeSecondCopy_length, padCopyProgram_length, secondCopyOffset,
    afterSecondCopy, finalCode, List.getElem?_cons_zero] at hAfter
  have e : 92+2*code.length+41+0 = 133+2*code.length := by omega
  rw [e] at hAfter
  simp [execute, step, hStop, hAfter, finishState]
  <;> simp only [Nat.two_mul]

theorem finish_halted (code : Program) (s : MachineState) :
    Halted (newtonProgram code) (finishState code s) := by
  have hAfter := after_instruction (beforeSecondCopy code) padCopyProgram (afterSecondCopy code)
    (.indexLiteral 2 0 (133+2*code.length)) 1
  change (newtonProgram code)[(beforeSecondCopy code).length+padCopyProgram.length+1]? = _ at hAfter
  simp only [beforeSecondCopy_length, padCopyProgram_length, secondCopyOffset,
    afterSecondCopy, finalCode, List.getElem?_cons_succ, List.getElem?_cons_zero] at hAfter
  have e : 92+2*code.length+41+1 = 134+2*code.length := by omega
  simpa only [Halted, finishState, e] using hAfter

structure Workspace (P n wb : ℕ) (s : MachineState) : Prop where
  capacity : s.indices 1024 = P
  precision : s.indices 1025 = n
  origin : s.indices 1026 = wb
  fbase : s.indices 1030 = wb
  gbase : s.indices 1031 = wb+2*P
  hbase : s.indices 1032 = wb+4*P
  rbase : s.indices 1033 = wb+6*P
  scratch : s.indices 1034 = wb+10*P

theorem Workspace.transport {P n wb : ℕ} {s s' : MachineState} (h : Workspace P n wb s)
    (hf : ∀ i, 1024 ≤ i → s'.indices i = s.indices i) : Workspace P n wb s' := by
  constructor
  · exact (hf _ (by decide)).trans h.capacity
  · exact (hf _ (by decide)).trans h.precision
  · exact (hf _ (by decide)).trans h.origin
  · exact (hf _ (by decide)).trans h.fbase
  · exact (hf _ (by decide)).trans h.gbase
  · exact (hf _ (by decide)).trans h.hbase
  · exact (hf _ (by decide)).trans h.rbase
  · exact (hf _ (by decide)).trans h.scratch

theorem initial_workspace (P n wb : ℕ) (s : MachineState)
    (hP : s.indices 1024 = P) (hN : s.indices 1025 = n) (hW : s.indices 1026 = wb) :
    Workspace P n wb (initialState s) := by
  constructor <;> simp [initialState, hP, hN, hW] <;> omega

theorem correction_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (correctionReady code s) := by
  apply h.transport
  intro i hi
  simp [correctionReady, Function.update_of_ne (by omega : i ≠ 15),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

theorem copy_workspace (code : Program) (destination pc : ℕ) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (copyReady code destination pc s) := by
  apply h.transport
  intro i hi
  simp [copyReady, Function.update_of_ne (by omega : i ≠ 17),
    Function.update_of_ne (by omega : i ≠ 16), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

theorem product_workspace (code : Program) {P n wb : ℕ} {s : MachineState}
    (h : Workspace P n wb s) : Workspace P n wb (productReady code s) := by
  apply h.transport
  intro i hi
  simp [productReady, Function.update_of_ne (by omega : i ≠ 18),
    Function.update_of_ne (by omega : i ≠ 17), Function.update_of_ne (by omega : i ≠ 16),
    Function.update_of_ne (by omega : i ≠ 15), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 2)]

theorem prefix_frame {memory memory' : ℕ → ℝ} (count source out span : ℕ)
    (hSep : source+2*count ≤ out ∨ out+span ≤ source)
    (hMem : ∀ addr, addr < out ∨ out+span ≤ addr → memory' addr = memory addr) :
    ∀ i < count, readComplex memory' source i = readComplex memory source i := by
  intro i hi
  apply readComplex_congr
  · apply hMem; rcases hSep with h | h <;> omega
  · apply hMem; rcases hSep with h | h <;> omega

theorem bridge_indices (code : Program) (destination pc : ℕ) (s : MachineState) (i : ℕ)
    (hi : 1035 ≤ i) :
    (initialState s).indices i = s.indices i ∧
    (correctionReady code s).indices i = s.indices i ∧
    (copyReady code destination pc s).indices i = s.indices i ∧
    (productReady code s).indices i = s.indices i ∧
    (finishState code s).indices i = s.indices i := by
  have h2 : i ≠ 2 := by omega
  have h3 : i ≠ 3 := by omega
  have h4 : i ≠ 4 := by omega
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h15 : i ≠ 15 := by omega
  have h16 : i ≠ 16 := by omega
  have h17 : i ≠ 17 := by omega
  have h18 : i ≠ 18 := by omega
  have h25 : i ≠ 1025 := by omega
  have h30 : i ≠ 1030 := by omega
  have h31 : i ≠ 1031 := by omega
  have h32 : i ≠ 1032 := by omega
  have h33 : i ≠ 1033 := by omega
  have h34 : i ≠ 1034 := by omega
  simp [initialState, correctionReady, copyReady, productReady, finishState,
    Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
    Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h15,
    Function.update_of_ne h16, Function.update_of_ne h17, Function.update_of_ne h18,
    Function.update_of_ne h25, Function.update_of_ne h30, Function.update_of_ne h31,
    Function.update_of_ne h32, Function.update_of_ne h33, Function.update_of_ne h34]

/-- One complete precision-doubling instruction trace, conditional only on
the explicitly quantified actual multiplication-program contract. -/
theorem newtonProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (P n wb : ℕ)
    (hn : 0 < n) (hnP : 2*n ≤ P) (f g : Polynomial ℂ)
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1024 = P) (hN : initial.indices 1025 = n)
    (hW : initial.indices 1026 = wb)
    (hF : ∀ i < P, readComplex initial.memory wb i = f.coeff i)
    (hG : ∀ i < P, readComplex initial.memory (wb+2*P) i = g.coeff i) :
    ∃ steps final, execute (newtonProgram code) steps initial = some final ∧
      Halted (newtonProgram code) final ∧ final.pc = 134+2*code.length ∧
      Workspace P (2*n) wb final ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (newtonStep f n g).coeff i) ∧
      (∀ i < P, readComplex final.memory wb i = f.coeff i) ∧
      (∀ addr, addr < wb+2*P ∨ wb+10*P+scratchWords P ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*clock P+48*P+101 := by
  have hPpos : 0 < P := by omega
  have hi := initial_workspace P n wb initial hP hN hW
  have hInit := initial_execute code initial hpc
  obtain ⟨t1, s1, ex1, stop1, pc1, words1, mem1, ix1, re1, cost1⟩ :=
    backend.run beforeFirstProduct (afterFirstProduct code) (.indexLiteral 2 0 (14+code.length))
      P wb (wb+2*P) (wb+6*P) f g (initialState initial) hPpos hf hg
      (Or.inl (by omega)) (Or.inl (by omega))
      (by simp [initialState, beforeFirstProduct, initialCode_length])
      (by simp [initialState, hP]) (by simp [initialState, hP])
      (by simp [initialState, hW]) (by simp [initialState, hW, hP]; omega)
      (by simp [initialState, hW, hP]; omega) (by simp [initialState, hW, hP]; omega)
      hF hG
  rw [← program_as_firstProduct code] at ex1 stop1
  have hs1 := hi.transport ix1
  have exb1 := correction_bridge_execute code s1 stop1
  have hbc := correction_workspace code hs1
  obtain ⟨sc, exc, stopc, pcc, outc⟩ :=
    correctionProgram_in_caller (beforeCorrection code) (afterCorrection code)
      (.indexLiteral 2 0 (37+code.length)) (2*n) (wb+6*P) (f*g) (correctionReady code s1)
      (by simp [correctionReady, beforeCorrection_length])
      (by simp [correctionReady, hs1.precision])
      (by simp [correctionReady, hs1.rbase])
      (fun i hi' => words1 i (by omega))
  rw [← program_as_correction code] at exc stopc
  have hsc := hbc.transport (fun i hi' => outc.indices i (by omega))
  have exb2 := first_copy_bridge_execute code sc stopc
  have hbp1 := copy_workspace code 1032 (firstCopyOffset code) hsc
  let Q : Polynomial ℂ := truncate (2*n) (2-f*g)
  obtain ⟨tp1, sp1, exp1, stopp1, pcp1, outp1, costp1⟩ :=
    padCopyProgram_in_caller (beforeFirstCopy code) (afterFirstCopy code)
      (.indexLiteral 2 0 (82+code.length)) P (2*n) (wb+6*P) (wb+4*P) Q hnP
      (Or.inr (Or.inl (by omega))) (copyReady code 1032 (firstCopyOffset code) sc)
      (by simp [copyReady, beforeFirstCopy_length])
      (by simp [copyReady, hsc.capacity]) (by simp [copyReady, hsc.precision])
      (by simp [copyReady, hsc.rbase]) (by simp [copyReady, hsc.hbase]) outc.coefficients
  rw [← program_as_firstCopy code] at exp1 stopp1
  have hsp1 := hbp1.transport (fun i hi' => outp1.indices i (by omega))
  have exb3 := second_product_bridge_execute code sp1 stopp1
  have hbp2 := product_workspace code hsp1
  have hG1 : ∀ i < P, readComplex s1.memory (wb+2*P) i = g.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) (wb+6*P) (4*P+scratchWords P)
      (Or.inl (by omega)) (by simpa [initialState, Nat.add_assoc] using mem1) i hi').trans (hG i hi')
  have hGc : ∀ i < P, readComplex sc.memory (wb+2*P) i = g.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) (wb+6*P) (2*(2*n)) (Or.inl (by omega)) outc.memory i hi').trans (hG1 i hi')
  have hGp1 : ∀ i < P, readComplex sp1.memory (wb+2*P) i = g.coeff i := by
    intro i hi'
    exact (prefix_frame P (wb+2*P) (wb+4*P) (2*P) (Or.inl (by omega)) outp1.memory i hi').trans (hGc i hi')
  have hQp1 : ∀ i < P, readComplex sp1.memory (wb+4*P) i = Q.coeff i := by
    intro i hi'
    simpa only [Q, truncate_idempotent] using outp1.coefficients i hi'
  have hQdegree : Q.degree < (P : WithBot ℕ) :=
    (truncate_degree (2*n) (2-f*g)).trans_le (by exact_mod_cast hnP)
  obtain ⟨t2, s2, ex2, stop2, pc2, words2, mem2, ix2, re2, cost2⟩ :=
    backend.run (beforeSecondProduct code) (afterSecondProduct code)
      (.indexLiteral 2 0 (88+2*code.length)) P (wb+2*P) (wb+4*P) (wb+6*P)
      g Q (productReady code sp1) hPpos hg hQdegree
      (Or.inl (by omega)) (Or.inl (by omega))
      (by simp [productReady, beforeSecondProduct_length])
      (by simp [productReady, hsp1.capacity]) (by simp [productReady, hsp1.capacity])
      (by simp [productReady, hsp1.gbase]) (by simp [productReady, hsp1.hbase])
      (by simp [productReady, hsp1.rbase]) (by simp [productReady, hsp1.scratch]; omega)
      hGp1 hQp1
  rw [← program_as_secondProduct code] at ex2 stop2
  have hs2 := hbp2.transport ix2
  have exb4 := second_copy_bridge_execute code s2 stop2
  have hbp3 := copy_workspace code 1031 (secondCopyOffset code) hs2
  obtain ⟨tp2, sp2, exp2, stopp2, pcp2, outp2, costp2⟩ :=
    padCopyProgram_in_caller (beforeSecondCopy code) (afterSecondCopy code)
      (.indexLiteral 2 0 (133+2*code.length)) P (2*n) (wb+6*P) (wb+2*P) (g*Q) hnP
      (Or.inr (Or.inl (by omega))) (copyReady code 1031 (secondCopyOffset code) s2)
      (by simp [copyReady, beforeSecondCopy_length])
      (by simp [copyReady, hs2.capacity]) (by simp [copyReady, hs2.precision])
      (by simp [copyReady, hs2.rbase]) (by simp [copyReady, hs2.gbase])
      (fun i hi' => words2 i (by omega))
  change execute (newtonProgram code) tp2 (copyReady code 1031 (secondCopyOffset code) s2) = some sp2 at exp2
  change (newtonProgram code)[sp2.pc]? = some (.indexLiteral 2 0 (133+2*code.length)) at stopp2
  have hsp2 := hbp3.transport (fun i hi' => outp2.indices i (by omega))
  have exb5 := finish_execute code sp2 stopp2
  have e0 := NLAScalarTrialSelector.execute_trans _ 14 t1 initial (initialState initial) s1 hInit ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (14+t1) 3 initial s1 (correctionReady code s1) e0 exb1
  have e2 := NLAScalarTrialSelector.execute_trans _ (14+t1+3) (correctionWork (2*n)) initial _ sc e1 exc
  have e3 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)) 5 initial sc _ e2 exb2
  have e4 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5) tp1 initial _ sp1 e3 exp1
  have e5 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5+tp1) 7 initial sp1 _ e4 exb3
  have e6 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5+tp1+7) t2 initial _ s2 e5 ex2
  have e7 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5+tp1+7+t2) 5 initial s2 _ e6 exb4
  have e8 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5+tp1+7+t2+5) tp2 initial _ sp2 e7 exp2
  have e9 := NLAScalarTrialSelector.execute_trans _ (14+t1+3+correctionWork (2*n)+5+tp1+7+t2+5+tp2) 2 initial sp2 _ e8 exb5
  have hF1 : ∀ i < P, readComplex s1.memory wb i = f.coeff i := by
    intro i hi'
    exact (prefix_frame P wb (wb+6*P) (4*P+scratchWords P) (Or.inl (by omega))
      (by simpa [initialState, Nat.add_assoc] using mem1) i hi').trans (hF i hi')
  have hFc : ∀ i < P, readComplex sc.memory wb i = f.coeff i := by
    intro i hi'
    exact (prefix_frame P wb (wb+6*P) (2*(2*n)) (Or.inl (by omega)) outc.memory i hi').trans (hF1 i hi')
  have hFp1 : ∀ i < P, readComplex sp1.memory wb i = f.coeff i := by
    intro i hi'
    exact (prefix_frame P wb (wb+4*P) (2*P) (Or.inl (by omega)) outp1.memory i hi').trans (hFc i hi')
  have hF2 : ∀ i < P, readComplex s2.memory wb i = f.coeff i := by
    intro i hi'
    exact (prefix_frame P wb (wb+6*P) (4*P+scratchWords P) (Or.inl (by omega))
      (by simpa [productReady, Nat.add_assoc] using mem2) i hi').trans (hFp1 i hi')
  have hFp2 : ∀ i < P, readComplex sp2.memory wb i = f.coeff i := by
    intro i hi'
    exact (prefix_frame P wb (wb+2*P) (2*P) (Or.inl (by omega)) outp2.memory i hi').trans (hF2 i hi')
  refine ⟨_, finishState code sp2, e9, finish_halted code sp2, rfl, ?_, ?_, hFp2, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [finishState] using hsp2.capacity,
      by simp [finishState, hsp2.precision],
      by simpa [finishState] using hsp2.origin,
      by simpa [finishState] using hsp2.fbase,
      by simpa [finishState] using hsp2.gbase,
      by simpa [finishState] using hsp2.hbase,
      by simpa [finishState] using hsp2.rbase,
      by simpa [finishState] using hsp2.scratch⟩
  · intro i hi'
    simpa only [finishState, Q, truncated_correction_step] using outp2.coefficients i hi'
  · intro addr haddr
    have a1 : addr < wb+6*P ∨ wb+6*P+4*P+scratchWords P ≤ addr := by rcases haddr with h | h <;> omega
    have ac : addr < wb+6*P ∨ wb+6*P+2*(2*n) ≤ addr := by rcases haddr with h | h <;> omega
    have ap1 : addr < wb+4*P ∨ wb+4*P+2*P ≤ addr := by rcases haddr with h | h <;> omega
    have ap2 : addr < wb+2*P ∨ wb+2*P+2*P ≤ addr := by rcases haddr with h | h <;> omega
    exact (outp2.memory addr ap2).trans ((mem2 addr a1).trans ((outp1.memory addr ap1).trans
      ((outc.memory addr ac).trans (mem1 addr a1))))
  · intro i hi'
    have bf (s : MachineState) := bridge_indices code 1031 (secondCopyOffset code) s i hi'
    have bf1 := bridge_indices code 1032 (firstCopyOffset code) sc i hi'
    calc
      (finishState code sp2).indices i = sp2.indices i := (bf sp2).2.2.2.2
      _ = (copyReady code 1031 (secondCopyOffset code) s2).indices i := outp2.indices i (by omega)
      _ = s2.indices i := (bf s2).2.2.1
      _ = (productReady code sp1).indices i := ix2 i (by omega)
      _ = sp1.indices i := (bf sp1).2.2.2.1
      _ = (copyReady code 1032 (firstCopyOffset code) sc).indices i := outp1.indices i (by omega)
      _ = sc.indices i := bf1.2.2.1
      _ = (correctionReady code s1).indices i := outc.indices i (by omega)
      _ = s1.indices i := (bf s1).2.1
      _ = (initialState initial).indices i := ix1 i (by omega)
      _ = initial.indices i := (bf initial).1
  · intro i hi'
    exact (outp2.registers i (by omega)).trans ((re2 i hi').trans
      ((outp1.registers i (by omega)).trans ((outc.registers i (by omega)).trans (re1 i hi'))))
  · have hcw := correctionWork_bound (2*n)
    omega

theorem newtonProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (P n wb : ℕ)
    (hn : 0 < n) (hnP : 2*n ≤ P) (f g : Polynomial ℂ)
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.indices 1024 = P) (hN : initial.indices 1025 = n)
    (hW : initial.indices 1026 = wb)
    (hF : ∀ i < P, readComplex initial.memory wb i = f.coeff i)
    (hG : ∀ i < P, readComplex initial.memory (wb+2*P) i = g.coeff i) :
    ∃ steps final, execute (embedProgram before (newtonProgram code) after stop) steps initial = some final ∧
      (embedProgram before (newtonProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(134+2*code.length) ∧ Workspace P (2*n) wb final ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (newtonStep f n g).coeff i) ∧
      (∀ i < P, readComplex final.memory wb i = f.coeff i) ∧
      (∀ addr, addr < wb+2*P ∨ wb+10*P+scratchWords P ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*clock P+48*P+101 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hSpace, hCoeff, hSource, hMem, hIx, hReal, hCost⟩ :=
    newtonProgram_correct code scratchWords clock backend P n wb hn hnP f g hf hg
      {initial with pc := 0} rfl hP hN hW hF hG
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (newtonProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (newtonProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, ?_, hCoeff, hSource, hMem, hIx, hReal, hCost⟩
  exact ⟨hSpace.capacity, hSpace.precision, hSpace.origin, hSpace.fbase,
    hSpace.gbase, hSpace.hbase, hSpace.rbase, hSpace.scratch⟩

/-- With a genuine reciprocal prefix at entry, the program produces the
next genuine reciprocal prefix. The polynomial witness is the exact
Newton update already identified by the executed ordinary output words. -/
theorem newtonProgram_doubles_precision (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (P n wb : ℕ)
    (hn : 0 < n) (hnP : 2*n ≤ P) (f g : Polynomial ℂ)
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (hPrecision : ReciprocalPrecision n f g)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1024 = P) (hN : initial.indices 1025 = n)
    (hW : initial.indices 1026 = wb)
    (hF : ∀ i < P, readComplex initial.memory wb i = f.coeff i)
    (hG : ∀ i < P, readComplex initial.memory (wb+2*P) i = g.coeff i) :
    ∃ steps final h, execute (newtonProgram code) steps initial = some final ∧
      Halted (newtonProgram code) final ∧ Workspace P (2*n) wb final ∧
      h.degree < ((2*n : ℕ) : WithBot ℕ) ∧ ReciprocalPrecision (2*n) f h ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = h.coeff i) ∧
      steps ≤ 2*clock P+48*P+101 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hSpace, hCoeff, hSource, hMem, hIx, hReal, hCost⟩ :=
    newtonProgram_correct code scratchWords clock backend P n wb hn hnP f g hf hg
      initial hpc hP hN hW hF hG
  exact ⟨t, final, newtonStep f n g, hRun, hHalt, hSpace,
    newtonStep_degree n f g, newtonStep_precision n f g hPrecision, hCoeff, hCost⟩

end NLANewtonStepMachine

end
