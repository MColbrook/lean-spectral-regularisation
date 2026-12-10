module

public import SpectralRegularisation.Implementation.PolynomialEuclideanMatrixWork

@[expose] public section

/-! Ordinary two-transform product and canonical coefficient storage for the
second return. Full support of the resulting transform is a separate semantic
fact; this program promises precisely the first parent-capacity coefficients. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace NLAPolynomialMatrixJoin

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra (Transform compose)
open NLAPolynomialFirstReturn (sequence sequence_execute)

attribute [local irreducible] run NLAPolynomialFirstReturn.sequence
  NLAToomMatrixCompositionMachine.compositionProgram NLAToomMatrixApplyMachine.matrixProgram
  NLAPolynomialTablePadMachine.tablesProgram NLAPolynomialEuclideanMatrix.cropProgram

def entry (T : Transform ℂ) : ℕ → Polynomial ℂ
  | 0 => T.a | 1 => T.b | 2 => T.c | _ => T.d

def allocation (k : ℕ) : List Assignment := [
  .literal 1550 0,.literal 1551 2,.literal 1560 (4+67*k),
  .add 1553 1600 1601,.literal 1561 8,.mul 1562 1500 1561,.add 1554 1553 1562,
  .add 1556 1554 1562,.mul 1559 1560 1500,.mul 1557 1559 1561,.add 1557 1556 1557,
  .mul 1558 1500 1561,.add 1558 1557 1558,.sub 1558 1558 1600]

def padArguments (second : Bool) : List Assignment := [
  .add 1420 1500 1550,.add 1421 (if second then 1554 else 1553) 1550,
  .add 1400 1600 (if second then 1522 else 1608),.add 1401 (if second then 1523 else 1609) 1550,
  .mul 1564 (if second then 1523 else 1609) 1551,
  .add 1402 1400 1564,.add 1403 (if second then 1523 else 1609) 1550,
  .add 1404 1402 1564,.add 1405 (if second then 1523 else 1609) 1550,
  .add 1406 1404 1564,.add 1407 (if second then 1523 else 1609) 1550]

def paddedProgram (second : Bool) : Program := sequence (program (padArguments second))
  (NLAPolynomialTablePadMachine.tablesProgram 4)

def productArguments : List Assignment := [
  .add 1170 1500 1550,.add 1171 1553 1550,
  .mul 1564 1500 1551,.add 1172 1171 1564,.add 1173 1172 1564,.add 1174 1173 1564,
  .add 1175 1554 1550,.add 1176 1175 1564,.add 1177 1176 1564,.add 1178 1177 1564,
  .add 1179 1556 1550]

def productProgram (k : ℕ) : Program := sequence (program productArguments)
  (NLAToomMatrixCompositionMachine.compositionProgram k)

def publishArguments : List Assignment := [.literal 1606 0,.add 1608 1522 1606,.add 1609 1523 1606]

def joinProgram (k : ℕ) : Program := sequence (program (allocation k))
  (sequence (paddedProgram false) (sequence (paddedProgram true)
    (sequence (productProgram k) (sequence NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments)))))

theorem allocation_values (k : ℕ) (s : MachineState) :
    let v := run (allocation k) s
    let P := s.indices 1500
    let pad := s.indices 1600+s.indices 1601
    let stride := (4+67*k)*P
    v.indices 1550 = 0 ∧ v.indices 1551 = 2 ∧ v.indices 1553 = pad ∧
      v.indices 1554 = pad+8*P ∧ v.indices 1556 = pad+16*P ∧ v.indices 1559 = stride ∧
      v.indices 1557 = pad+16*P+8*stride ∧ v.indices 1558 = s.indices 1601+24*P+8*stride := by
  dsimp only
  simp [allocation,run,applyAssignment,value,destination,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm]
  omega

theorem allocation_frame (k : ℕ) (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (hScratch : i < 1550 ∨ 1570 ≤ i) : (run (allocation k) s).indices i = s.indices i := by
  apply run_index_outside
  simp [allocation,destination]
  omega

theorem padArguments_values (second : Bool) (s : MachineState) (hZero : s.indices 1550 = 0)
    (hTwo : s.indices 1551 = 2) :
    let v := run (padArguments second) s
    let count := s.indices (if second then 1523 else 1609)
    let base := s.indices 1600+s.indices (if second then 1522 else 1608)
    v.indices 1420 = s.indices 1500 ∧ v.indices 1421 = s.indices (if second then 1554 else 1553) ∧
      (∀ r < 4, v.indices (1400+2*r) = base+2*count*r) ∧
      (∀ r < 4, v.indices (1401+2*r) = count) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · cases second <;> simp [padArguments,run,applyAssignment,value,destination,hZero]
  · cases second <;> simp [padArguments,run,applyAssignment,value,destination,hZero]
  · intro r hr
    interval_cases r <;> cases second <;> simp [padArguments,run,applyAssignment,value,destination,hZero,hTwo] <;> omega
  · intro r hr
    interval_cases r <;> cases second <;> simp [padArguments,run,applyAssignment,value,destination,hZero]

theorem padArguments_frame (second : Bool) (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h64 : i ≠ 1564) :
    (run (padArguments second) s).indices i = s.indices i := by
  apply run_index_outside
  cases second <;> simp [padArguments,destination] <;> omega

theorem paddedProgram_correct (second : Bool) (P count base target : ℕ) (T : Transform ℂ)
    (hCount : count ≤ P) (hDegree : ∀ r < 4, (entry T r).degree < (count : WithBot ℕ))
    (hBefore : base+8*count ≤ target) (initial : MachineState) (hpc : initial.pc = 0)
    (hZero : initial.indices 1550 = 0) (hTwo : initial.indices 1551 = 2) (hP : initial.indices 1500 = P)
    (hSource : initial.indices 1600+initial.indices (if second then 1522 else 1608) = base)
    (hLength : initial.indices (if second then 1523 else 1609) = count)
    (hTarget : initial.indices (if second then 1554 else 1553) = target)
    (hWords : ∀ r < 4, ∀ i < count, readComplex initial.memory (base+2*count*r) i = (entry T r).coeff i) :
    ∃ ticks final, execute (paddedProgram second) ticks initial = some final ∧ Halted (paddedProgram second) final ∧
      final.pc = 201 ∧ (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (entry T r).coeff i) ∧
      (∀ x, x < target ∨ target+8*P ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1564 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 76*P+149 := by
  let ready := run (padArguments second) initial
  obtain ⟨countA,targetA,sourceA,countsA⟩ := padArguments_values second initial hZero hTwo
  have source (r : ℕ) (hr : r < 4) : ready.indices (1400+2*r) = base+2*count*r := by simpa only [hSource,hLength] using sourceA r hr
  have counts (r : ℕ) (hr : r < 4) : ready.indices (1401+2*r) = count := (countsA r hr).trans hLength
  obtain ⟨tp,v,ep,sp,pcP,coeffP,memP,ixP,regP,costP⟩ :=
    NLAPolynomialTablePadMachine.tablesProgram_correct 4 P target (entry T) {ready with pc := 0} rfl (by decide)
      (countA.trans hP) (targetA.trans hTarget)
      (by intro r hr;rw [counts r hr];exact hCount)
      (by intro r hr;rw [counts r hr];exact hDegree r hr)
      (by intro r hr;rw [source r hr,counts r hr];interval_cases r <;> omega)
      (by
        intro r hr i hi
        change i < ready.indices (1401+2*r) at hi
        rw [counts r hr] at hi
        change readComplex ready.memory (ready.indices (1400+2*r)) i = _
        rw [source r hr,show ready.memory = initial.memory from run_memory _ _]
        exact hWords r hr i hi)
  obtain ⟨ea,sa,pcA⟩ := program_correct (padArguments second) initial hpc
  have all := sequence_execute (program (padArguments second)) (NLAPolynomialTablePadMachine.tablesProgram 4)
    11 tp initial ready v ea sa ep sp
  refine ⟨11+1+tp,_,all.1,all.2,?_,coeffP,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,padArguments,pcP]
  · intro x hx
    change v.memory x = initial.memory x
    exact (memP x (by omega)).trans (congrFun (run_memory (padArguments second) initial) x)
  · intro i hi h64
    exact (ixP i (by omega) (by omega) (by omega)).trans (padArguments_frame second initial i hi h64)
  · intro i hi
    exact (regP i hi).trans (congrFun (run_reals (padArguments second) initial) i)

theorem row_end (base count r : ℕ) (hr : r < 4) : base+2*count*r+2*count ≤ base+8*count := by
  interval_cases r <;> omega

theorem stride_ge (k P : ℕ) : P ≤ (4+67*k)*P := by rw [Nat.add_mul];omega

theorem productArguments_values (s : MachineState) (P left right out : ℕ)
    (hZero : s.indices 1550 = 0) (hTwo : s.indices 1551 = 2) (hP : s.indices 1500 = P)
    (hLeft : s.indices 1553 = left) (hRight : s.indices 1554 = right) (hOut : s.indices 1556 = out) :
    let v := run productArguments s
    v.indices 1170 = P ∧ v.indices 1179 = out ∧
      (∀ r < 4, v.indices (1171+r) = left+2*P*r) ∧
      (∀ r < 4, v.indices (1175+r) = right+2*P*r) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp [productArguments,run,applyAssignment,value,destination,hZero,hP]
  · simp [productArguments,run,applyAssignment,value,destination,hZero,hOut]
  · intro r hr
    interval_cases r <;> simp [productArguments,run,applyAssignment,value,destination,hZero,hTwo,hP,hLeft] <;> omega
  · intro r hr
    interval_cases r <;> simp [productArguments,run,applyAssignment,value,destination,hZero,hTwo,hP,hRight] <;> omega

theorem productArguments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h64 : i ≠ 1564) :
    (run productArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [productArguments,destination]
  omega

theorem productProgram_correct (k P left right out : ℕ) (hk : 2 ≤ k) (hPositive : 0 < P)
    (S R : Transform ℂ) (hS : ∀ r < 4, (entry S r).degree < (P : WithBot ℕ))
    (hR : ∀ r < 4, (entry R r).degree < (P : WithBot ℕ))
    (hBeforeLeft : left+8*P ≤ out) (hBeforeRight : right+8*P ≤ out)
    (initial : MachineState) (hpc : initial.pc = 0) (hZero : initial.indices 1550 = 0)
    (hTwo : initial.indices 1551 = 2) (hP : initial.indices 1500 = P)
    (hLeft : initial.indices 1553 = left) (hRight : initial.indices 1554 = right) (hOut : initial.indices 1556 = out)
    (hWordsLeft : ∀ r < 4, ∀ i < P, readComplex initial.memory (left+2*P*r) i = (entry S r).coeff i)
    (hWordsRight : ∀ r < 4, ∀ i < P, readComplex initial.memory (right+2*P*r) i = (entry R r).coeff i) :
    let stride := (4+67*k)*P
    ∃ ticks final, execute (productProgram k) ticks initial = some final ∧ Halted (productProgram k) final ∧
      final.pc = 24+2*(NLAToomMatrixApplyMachine.matrixProgram k).length ∧
      (∀ r < 4, ∀ i < 2*P-1,
        readComplex final.memory (NLAPolynomialEuclideanMatrix.cropSource out stride r) i = (entry (compose S R) r).coeff i) ∧
      (∀ x, x < out ∨ out+8*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1564 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k P+88*(2*P-1)+184 := by
  dsimp only
  let ready := run productArguments initial
  obtain ⟨countA,outA,leftA,rightA⟩ := productArguments_values initial P left right out hZero hTwo hP hLeft hRight hOut
  have beforeLeft (r : ℕ) (hr : r < 4) : left+2*P*r+2*P ≤ out := (row_end left P r hr).trans hBeforeLeft
  have beforeRight (r : ℕ) (hr : r < 4) : right+2*P*r+2*P ≤ out := (row_end right P r hr).trans hBeforeRight
  have wordsLeft (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
      readComplex ready.memory (left+2*P*r) i = (entry S r).coeff i := by
    rw [show ready.memory = initial.memory from run_memory _ _]
    exact hWordsLeft r hr i hi
  have wordsRight (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
      readComplex ready.memory (right+2*P*r) i = (entry R r).coeff i := by
    rw [show ready.memory = initial.memory from run_memory _ _]
    exact hWordsRight r hr i hi
  obtain ⟨tm,v,em,sm,pcM,countM,outM,strideM,lastM,c00,c10,c01,c11,memM,ixM,regM,costM⟩ :=
    NLAToomMatrixCompositionMachine.compositionProgram_correct k hk P
      left (left+2*P) (left+4*P) (left+6*P) right (right+2*P) (right+4*P) (right+6*P) out hPositive
      (by simpa using beforeLeft 0 (by decide)) (by simpa using beforeLeft 1 (by decide))
      (by simpa [show 2*P*2 = 4*P by ring] using beforeLeft 2 (by decide))
      (by simpa [show 2*P*3 = 6*P by ring] using beforeLeft 3 (by decide))
      (by simpa using beforeRight 0 (by decide)) (by simpa using beforeRight 1 (by decide))
      (by simpa [show 2*P*2 = 4*P by ring] using beforeRight 2 (by decide))
      (by simpa [show 2*P*3 = 6*P by ring] using beforeRight 3 (by decide))
      S.a S.b S.c S.d R.a R.b R.c R.d
      (hS 0 (by decide)) (hS 1 (by decide)) (hS 2 (by decide)) (hS 3 (by decide))
      (hR 0 (by decide)) (hR 1 (by decide)) (hR 2 (by decide)) (hR 3 (by decide))
      {ready with pc := 0} rfl countA
      (by simpa using leftA 0 (by decide)) (by simpa using leftA 1 (by decide))
      (by simpa [show 2*P*2 = 4*P by ring] using leftA 2 (by decide))
      (by simpa [show 2*P*3 = 6*P by ring] using leftA 3 (by decide))
      (by simpa using rightA 0 (by decide)) (by simpa using rightA 1 (by decide))
      (by simpa [show 2*P*2 = 4*P by ring] using rightA 2 (by decide))
      (by simpa [show 2*P*3 = 6*P by ring] using rightA 3 (by decide)) outA
      (by simpa [entry] using wordsLeft 0 (by decide)) (by simpa [entry] using wordsLeft 1 (by decide))
      (by simpa [entry,show 2*P*2 = 4*P by ring] using wordsLeft 2 (by decide))
      (by simpa [entry,show 2*P*3 = 6*P by ring] using wordsLeft 3 (by decide))
      (by simpa [entry] using wordsRight 0 (by decide)) (by simpa [entry] using wordsRight 1 (by decide))
      (by simpa [entry,show 2*P*2 = 4*P by ring] using wordsRight 2 (by decide))
      (by simpa [entry,show 2*P*3 = 6*P by ring] using wordsRight 3 (by decide))
  obtain ⟨ea,sa,pcA⟩ := program_correct productArguments initial hpc
  have all := sequence_execute (program productArguments) (NLAToomMatrixCompositionMachine.compositionProgram k)
    11 tm initial ready v ea sa em sm
  refine ⟨11+1+tm,_,all.1,all.2,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,productArguments,pcM]
    omega
  · intro r hr i hi
    interval_cases r
    · simpa [relocateState,NLAPolynomialEuclideanMatrix.cropSource,entry,compose] using c00 i hi
    · simpa [relocateState,NLAPolynomialEuclideanMatrix.cropSource,entry,compose] using c01 i hi
    · simpa [relocateState,NLAPolynomialEuclideanMatrix.cropSource,entry,compose] using c10 i hi
    · simpa [relocateState,NLAPolynomialEuclideanMatrix.cropSource,entry,compose] using c11 i hi
  · simpa [relocateState,ready,run_memory] using memM
  · intro i hi h64
    exact (ixM i (by omega)).trans (productArguments_frame initial i hi h64)
  · intro i hi
    exact (regM i hi).trans (congrFun (run_reals productArguments initial) i)

theorem publishArguments_values (s : MachineState) :
    (run publishArguments s).indices 1608 = s.indices 1522 ∧
      (run publishArguments s).indices 1609 = s.indices 1523 ∧ (run publishArguments s).indices 1606 = 0 := by
  simp [publishArguments,run,applyAssignment,value,destination]

theorem publishArguments_frame (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (h6 : i ≠ 1606) (h8 : i ≠ 1608) (h9 : i ≠ 1609) :
    (run publishArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [publishArguments,destination]
  omega

theorem stage_lengths (k : ℕ) : (paddedProgram false).length = 202 ∧ (paddedProgram true).length = 202 ∧
    (productProgram k).length = 25+2*(NLAToomMatrixApplyMachine.matrixProgram k).length ∧
      (joinProgram k).length = 658+2*(NLAToomMatrixApplyMachine.matrixProgram k).length := by
  have crop := (NLAPolynomialEuclideanMatrix.stage_lengths k).2.2.2.2.1
  simp [paddedProgram,productProgram,joinProgram,NLAPolynomialFirstReturn.sequence_length,
    program_length,padArguments,allocation,productArguments,publishArguments,
    NLAPolynomialTablePadMachine.tablesProgram_length,NLAToomMatrixCompositionMachine.compositionProgram_length,crop]
  omega

theorem product_sources_before (P stride out r : ℕ) (hStride : P ≤ stride) (hr : r < 4) :
    NLAPolynomialEuclideanMatrix.cropSource out stride r+2*P ≤ out+8*stride := by
  interval_cases r <;> simp [NLAPolynomialEuclideanMatrix.cropSource] <;> omega

theorem join_windows (arena front P stride x : ℕ)
    (hx : x < arena+front ∨ arena+(front+24*P+8*stride) ≤ x) :
    let pad := arena+front
    let out := pad+16*P
    let target := out+8*stride
    (x < target ∨ target+8*P ≤ x) ∧ (x < out ∨ out+8*stride ≤ x) ∧
      (x < pad+8*P ∨ pad+8*P+8*P ≤ x) ∧ (x < pad ∨ pad+8*P ≤ x) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem composed_clock_bound (P clock tl tr tm tc : ℕ)
    (hl : tl ≤ 76*P+149) (hr : tr ≤ 76*P+149)
    (hm : tm ≤ 8*clock+88*(2*P-1)+184) (hc : tc ≤ 76*P+157) :
    14+1+(tl+1+(tr+1+(tm+1+(tc+1+3)))) ≤ 8*clock+228*P+88*(2*P-1)+661 := by omega

theorem joinProgram_correct (k : ℕ) (hk : 2 ≤ k) (S R : Transform ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hPositive : 0 < initial.indices 1500)
    (hCountS : initial.indices 1609 ≤ initial.indices 1500) (hCountR : initial.indices 1523 ≤ initial.indices 1500)
    (hDegreeS : ∀ r < 4, (entry S r).degree < (initial.indices 1609 : WithBot ℕ))
    (hDegreeR : ∀ r < 4, (entry R r).degree < (initial.indices 1523 : WithBot ℕ))
    (hBeforeS : initial.indices 1608+8*initial.indices 1609 ≤ initial.indices 1601)
    (hBeforeR : initial.indices 1522+8*initial.indices 1523 ≤ initial.indices 1601)
    (hWordsS : ∀ r < 4, ∀ i < initial.indices 1609,
      readComplex initial.memory (initial.indices 1600+initial.indices 1608+2*initial.indices 1609*r) i = (entry S r).coeff i)
    (hWordsR : ∀ r < 4, ∀ i < initial.indices 1523,
      readComplex initial.memory (initial.indices 1600+initial.indices 1522+2*initial.indices 1523*r) i = (entry R r).coeff i) :
    let P := initial.indices 1500
    let pad := initial.indices 1600+initial.indices 1601
    let out := pad+16*P
    let stride := (4+67*k)*P
    let target := out+8*stride
    let frontier := initial.indices 1601+24*P+8*stride
    ∃ ticks final, execute (joinProgram k) ticks initial = some final ∧ Halted (joinProgram k) final ∧
      final.pc = (joinProgram k).length-1 ∧
      final.indices 1608 = target-initial.indices 1600 ∧ final.indices 1609 = P ∧ final.indices 1606 = 0 ∧
      final.indices 1601 = frontier ∧
      (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (entry (compose S R) r).coeff i) ∧
      (∀ x, x < pad ∨ initial.indices 1600+frontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → (i < 1550 ∨ 1570 ≤ i) → i ≠ 1522 → i ≠ 1523 → i ≠ 1601 →
        i ≠ 1606 → i ≠ 1608 → i ≠ 1609 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k P+228*P+88*(2*P-1)+661 := by
  dsimp only
  let P := initial.indices 1500
  let pad := initial.indices 1600+initial.indices 1601
  let right := pad+8*P
  let out := pad+16*P
  let stride := (4+67*k)*P
  let target := out+8*stride
  let frontier := initial.indices 1601+24*P+8*stride
  let baseS := initial.indices 1600+initial.indices 1608
  let baseR := initial.indices 1600+initial.indices 1522
  let ready := run (allocation k) initial
  have old (i : ℕ) (hi : 1500 ≤ i) (hScratch : i < 1550 ∨ 1570 ≤ i) : ready.indices i = initial.indices i :=
    allocation_frame k initial i hi hScratch
  obtain ⟨zeroA,twoA,leftA,rightA,outA,strideA,targetA,frontA⟩ := allocation_values k initial
  have parentA : ready.indices 1500 = P := old 1500 (by decide) (Or.inl (by decide))
  have beforeS : baseS+8*initial.indices 1609 ≤ pad := by
    simpa only [baseS,pad,Nat.add_assoc] using Nat.add_le_add_left hBeforeS (initial.indices 1600)
  have beforeR : baseR+8*initial.indices 1523 ≤ pad := by
    simpa only [baseR,pad,Nat.add_assoc] using Nat.add_le_add_left hBeforeR (initial.indices 1600)
  obtain ⟨tl,vl,el,sl,pcL,wordsL,memL,metaL,regL,costL⟩ := paddedProgram_correct false P
    (initial.indices 1609) baseS pad S hCountS hDegreeS beforeS {ready with pc := 0} rfl zeroA twoA parentA
    (by
      change ready.indices 1600+ready.indices 1608 = baseS
      rw [old 1600 (by decide) (Or.inr (by decide)),old 1608 (by decide) (Or.inr (by decide))])
    (old 1609 (by decide) (Or.inr (by decide))) leftA
    (by
      intro r hr i hi
      change readComplex ready.memory (baseS+2*initial.indices 1609*r) i = _
      rw [show ready.memory = initial.memory from run_memory _ _]
      exact hWordsS r hr i hi)
  have oldL (i : ℕ) (hi : 1500 ≤ i) (hScratch : i < 1550 ∨ 1570 ≤ i) : vl.indices i = initial.indices i :=
    (metaL i hi (by omega)).trans (old i hi hScratch)
  have wordsROld (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < initial.indices 1523) :
      readComplex vl.memory (baseR+2*initial.indices 1523*r) i = (entry R r).coeff i := by
    have h := NLAPolynomialEuclideanMatrix.readComplex_before ready.memory vl.memory
      (baseR+2*initial.indices 1523*r) (initial.indices 1523) pad i hi
      ((row_end baseR (initial.indices 1523) r hr).trans beforeR) (fun x hx => memL x (Or.inl hx))
    rw [show ready.memory = initial.memory from run_memory _ _] at h
    exact h.trans (hWordsR r hr i hi)
  have beforeRight : baseR+8*initial.indices 1523 ≤ right := beforeR.trans (Nat.le_add_right _ _)
  obtain ⟨tr,vr,er,sr,pcR,wordsR,memR,metaR,regR,costR⟩ := paddedProgram_correct true P
    (initial.indices 1523) baseR right R hCountR hDegreeR beforeRight {vl with pc := 0} rfl
    ((metaL 1550 (by decide) (by decide)).trans zeroA)
    ((metaL 1551 (by decide) (by decide)).trans twoA)
    ((metaL 1500 (by decide) (by decide)).trans parentA)
    (by
      change vl.indices 1600+vl.indices 1522 = baseR
      rw [oldL 1600 (by decide) (Or.inr (by decide)),oldL 1522 (by decide) (Or.inl (by decide))])
    (oldL 1523 (by decide) (Or.inl (by decide)))
    ((metaL 1554 (by decide) (by decide)).trans rightA) wordsROld
  have metaRP (i : ℕ) (hi : 1500 ≤ i) (h64 : i ≠ 1564) : vr.indices i = ready.indices i :=
    (metaR i hi h64).trans (metaL i hi h64)
  have wordsLeft (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
      readComplex vr.memory (pad+2*P*r) i = (entry S r).coeff i :=
    (NLAPolynomialEuclideanMatrix.readComplex_before vl.memory vr.memory (pad+2*P*r) P right i hi
      (row_end pad P r hr) (fun x hx => memR x (Or.inl hx))).trans (wordsL r hr i hi)
  have degreeSP (r : ℕ) (hr : r < 4) : (entry S r).degree < (P : WithBot ℕ) :=
    (hDegreeS r hr).trans_le (by exact_mod_cast hCountS)
  have degreeRP (r : ℕ) (hr : r < 4) : (entry R r).degree < (P : WithBot ℕ) :=
    (hDegreeR r hr).trans_le (by exact_mod_cast hCountR)
  have leftBefore : pad+8*P ≤ out := Nat.add_le_add_left (Nat.mul_le_mul_right P (by decide : 8 ≤ 16)) pad
  have rightBefore : right+8*P ≤ out := by
    have h : right+8*P = out := by dsimp only [right,out];ring
    exact h.le
  obtain ⟨tm,vm,em,sm,pcM,wordsM,memM,metaM,regM,costM⟩ := productProgram_correct k P pad right out hk hPositive
    S R degreeSP degreeRP leftBefore rightBefore {vr with pc := 0} rfl
    ((metaRP 1550 (by decide) (by decide)).trans zeroA)
    ((metaRP 1551 (by decide) (by decide)).trans twoA)
    ((metaRP 1500 (by decide) (by decide)).trans parentA)
    ((metaRP 1553 (by decide) (by decide)).trans leftA)
    ((metaRP 1554 (by decide) (by decide)).trans rightA)
    ((metaRP 1556 (by decide) (by decide)).trans outA) wordsLeft wordsR
  have metaMP (i : ℕ) (hi : 1500 ≤ i) (h64 : i ≠ 1564) : vm.indices i = ready.indices i :=
    (metaM i hi h64).trans (metaRP i hi h64)
  obtain ⟨tc,vc,ec,sc,pcC,wordsC,ptrC,countC,frontC,memC,metaC,regC,costC⟩ :=
    NLAPolynomialEuclideanMatrix.cropProgram_correct P out stride target (initial.indices 1600) frontier (entry (compose S R))
      {vm with pc := 0} rfl
      ((metaMP 1550 (by decide) (by decide)).trans zeroA)
      ((metaMP 1551 (by decide) (by decide)).trans twoA)
      ((metaMP 1500 (by decide) (by decide)).trans parentA)
      ((metaMP 1556 (by decide) (by decide)).trans outA)
      ((metaMP 1559 (by decide) (by decide)).trans strideA)
      ((metaMP 1557 (by decide) (by decide)).trans targetA)
      ((metaMP 1600 (by decide) (by decide)).trans (old 1600 (by decide) (Or.inr (by decide))))
      ((metaMP 1558 (by decide) (by decide)).trans frontA)
      (by intro r hr;exact product_sources_before P stride out r (stride_ge k P) hr)
      (by intro r hr i hi;exact wordsM r hr i (by omega))
  let result := run publishArguments {vc with pc := 0}
  obtain ⟨matrixJ,countJ,zeroJ⟩ := publishArguments_values {vc with pc := 0}
  have matrixResult : result.indices 1608 = target-initial.indices 1600 := matrixJ.trans ptrC
  have countResult : result.indices 1609 = P := countJ.trans countC
  have frontierResult : result.indices 1601 = frontier :=
    (publishArguments_frame _ 1601 (by decide) (by decide) (by decide) (by decide)).trans frontC
  obtain ⟨ep,sp,pcP⟩ := program_correct publishArguments {vc with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct (allocation k) initial hpc
  have last := sequence_execute NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments) tc 3
    {vm with pc := 0} vc result ec sc ep sp
  have lastM := sequence_execute (productProgram k) (sequence NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments))
    tm (tc+1+3) {vr with pc := 0} vm (relocateState NLAPolynomialEuclideanMatrix.cropProgram.length result) em sm last.1 last.2
  have lastR := sequence_execute (paddedProgram true)
    (sequence (productProgram k) (sequence NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments)))
    tr (tm+1+(tc+1+3)) {vl with pc := 0} vr
    (relocateState (productProgram k).length (relocateState NLAPolynomialEuclideanMatrix.cropProgram.length result)) er sr lastM.1 lastM.2
  have lastL := sequence_execute (paddedProgram false)
    (sequence (paddedProgram true) (sequence (productProgram k) (sequence NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments))))
    tl (tr+1+(tm+1+(tc+1+3))) {ready with pc := 0} vl
    (relocateState (paddedProgram true).length (relocateState (productProgram k).length
      (relocateState NLAPolynomialEuclideanMatrix.cropProgram.length result))) el sl lastR.1 lastR.2
  have all := sequence_execute (program (allocation k))
    (sequence (paddedProgram false) (sequence (paddedProgram true)
      (sequence (productProgram k) (sequence NLAPolynomialEuclideanMatrix.cropProgram (program publishArguments)))))
    14 (tl+1+(tr+1+(tm+1+(tc+1+3)))) initial ready
    (relocateState (paddedProgram false).length (relocateState (paddedProgram true).length
      (relocateState (productProgram k).length (relocateState NLAPolynomialEuclideanMatrix.cropProgram.length result))))
    ea sa lastL.1 lastL.2
  refine ⟨14+1+(tl+1+(tr+1+(tm+1+(tc+1+3)))),_,all.1,all.2,?_,matrixResult,countResult,zeroJ,frontierResult,?_,?_,?_,?_,?_⟩
  · obtain ⟨lenL,lenR,lenM,lenAll⟩ := stage_lengths k
    have lenC := (NLAPolynomialEuclideanMatrix.stage_lengths k).2.2.2.2.1
    simp [relocateState,program_length,allocation,lenL,lenR,lenM,lenC,lenAll,result,run_pc,publishArguments]
    omega
  · intro r hr i hi
    change readComplex result.memory (target+2*P*r) i = _
    rw [show result.memory = vc.memory from run_memory _ _]
    exact wordsC r hr i hi
  · intro x hx
    change result.memory x = initial.memory x
    rw [show result.memory = vc.memory from run_memory _ _]
    obtain ⟨hxC,hxM,hxR,hxL⟩ := join_windows (initial.indices 1600) (initial.indices 1601) P stride x hx
    exact (memC x hxC).trans ((memM x hxM).trans ((memR x hxR).trans
      ((memL x hxL).trans (congrFun (run_memory (allocation k) initial) x))))
  · intro i hi hScratch h22 h23 h1 h6 h8 h9
    change result.indices i = initial.indices i
    exact (publishArguments_frame _ i hi h6 h8 h9).trans
      ((metaC i hi (by omega) h22 h23 h1).trans ((metaMP i hi (by omega)).trans (old i hi hScratch)))
  · intro i hi
    change result.registers i = initial.registers i
    rw [show result.registers = vc.registers from run_reals _ _]
    exact (regC i (by omega)).trans ((regM i hi).trans ((regR i (by omega)).trans
      ((regL i (by omega)).trans (congrFun (run_reals (allocation k) initial) i))))
  · exact composed_clock_bound P (NLAToomRootExecution.rootClock k P) tl tr tm tc costL costR costM costC

theorem joinProgram_in_caller (before after : Program) (stop : Instruction) (k : ℕ) (hk : 2 ≤ k) (S R : Transform ℂ)
    (initial : MachineState) (hpc : initial.pc = before.length) (hPositive : 0 < initial.indices 1500)
    (hCountS : initial.indices 1609 ≤ initial.indices 1500) (hCountR : initial.indices 1523 ≤ initial.indices 1500)
    (hDegreeS : ∀ r < 4, (entry S r).degree < (initial.indices 1609 : WithBot ℕ))
    (hDegreeR : ∀ r < 4, (entry R r).degree < (initial.indices 1523 : WithBot ℕ))
    (hBeforeS : initial.indices 1608+8*initial.indices 1609 ≤ initial.indices 1601)
    (hBeforeR : initial.indices 1522+8*initial.indices 1523 ≤ initial.indices 1601)
    (hWordsS : ∀ r < 4, ∀ i < initial.indices 1609,
      readComplex initial.memory (initial.indices 1600+initial.indices 1608+2*initial.indices 1609*r) i = (entry S r).coeff i)
    (hWordsR : ∀ r < 4, ∀ i < initial.indices 1523,
      readComplex initial.memory (initial.indices 1600+initial.indices 1522+2*initial.indices 1523*r) i = (entry R r).coeff i) :
    let P := initial.indices 1500
    let pad := initial.indices 1600+initial.indices 1601
    let out := pad+16*P
    let stride := (4+67*k)*P
    let target := out+8*stride
    let frontier := initial.indices 1601+24*P+8*stride
    ∃ ticks final, execute (embedProgram before (joinProgram k) after stop) ticks initial = some final ∧
      (embedProgram before (joinProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((joinProgram k).length-1) ∧
      final.indices 1608 = target-initial.indices 1600 ∧ final.indices 1609 = P ∧ final.indices 1606 = 0 ∧
      final.indices 1601 = frontier ∧
      (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (entry (compose S R) r).coeff i) ∧
      (∀ x, x < pad ∨ initial.indices 1600+frontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → (i < 1550 ∨ 1570 ≤ i) → i ≠ 1522 → i ≠ 1523 → i ≠ 1601 →
        i ≠ 1606 → i ≠ 1608 → i ≠ 1609 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k P+228*P+88*(2*P-1)+661 := by
  dsimp only
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := joinProgram_correct k hk S R
    {initial with pc := 0} rfl hPositive hCountS hCountR hDegreeS hDegreeR hBeforeS hBeforeR hWordsS hWordsR
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (joinProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,embedProgram_halt_target before (joinProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩
end NLAPolynomialMatrixJoin
end
