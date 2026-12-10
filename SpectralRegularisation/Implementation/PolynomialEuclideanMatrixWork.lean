module

public import SpectralRegularisation.Implementation.PolynomialTablePadMachineWork
public import SpectralRegularisation.Implementation.ToomMatrixCompositionMachineWork
public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.PolynomialEuclideanPrefixBoundWork
public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork

@[expose] public section

/-! Construction of the actual Euclidean prefix E(Q)R from ordinary returned
matrix/quotient words. Intermediate products are cropped only at a separately
justified coefficient capacity; no input prefix-matrix table is supplied. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialEuclideanMatrix

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)

attribute [local irreducible] run NLAPolynomialFirstReturn.sequence
  NLAToomMatrixApplyMachine.matrixProgram NLAToomMatrixCompositionMachine.compositionProgram
  NLAPolynomialTablePadMachine.tablesProgram NLAComplexPolynomialScale.scaleProgram
  NLAPolynomialPadCopy.padCopyProgram

def allocation (k : ℕ) : List Assignment := [
  .literal 1550 0,.literal 1551 2,.literal 1560 (4+67*k),.literal 1562 1,
  .add 1552 1500 1525,.add 1553 1600 1601,.add 1561 1553 1562,.add 1554 1553 1551,
  .mul 1559 1560 1552,
  .literal 1563 12,.mul 1555 1552 1563,.add 1555 1554 1555,
  .mul 1564 1552 1551,.add 1556 1555 1564,
  .literal 1563 8,.mul 1557 1559 1563,.add 1557 1556 1557,
  .mul 1558 1500 1563,.add 1558 1557 1558,.sub 1558 1558 1600,
  .mul 1565 1552 1563,.add 1565 1554 1565,
  .literal 1563 10,.mul 1566 1552 1563,.add 1566 1554 1566,
  .mul 1564 1609 1551,
  .add 1400 1600 1608,.add 1401 1609 1550,
  .add 1402 1400 1564,.add 1403 1609 1550,
  .add 1404 1402 1564,.add 1405 1609 1550,
  .add 1406 1404 1564,.add 1407 1609 1550,
  .add 1408 1600 1524,.add 1409 1525 1550,
  .add 1410 1553 1550,.literal 1411 1,
  .add 1420 1552 1550,.add 1421 1554 1550,
  .mul 1564 1552 1551,.add 1567 1554 1564,.add 1568 1567 1564,.add 1569 1568 1564]

def oneProgram : Program := [
  .literal 0 1 1,.write 1553 0 2,.literal 0 0 3,.write 1561 0 4,.halt]

def oneResult (s : MachineState) : MachineState := {s with
  pc := 4
  registers := Function.update s.registers 0 0
  memory := Function.update (Function.update s.memory (s.indices 1553) 1) (s.indices 1561) 0}

def negativeArguments : List Assignment := [.add 15 1565 1550,.add 16 1552 1550]
def negativeScalarProgram : Program := [.literal 8 (-1) 1,.literal 9 0 2,.halt]
def negativeScalarResult (s : MachineState) : MachineState :=
  {s with pc := 2,registers := Function.update (Function.update s.registers 8 (-1)) 9 0}

def zeroArguments : List Assignment := [
  .add 0 1552 1550,.literal 1 0,.literal 16 0,.add 17 1555 1550]

def compositionArguments : List Assignment := [
  .add 1170 1552 1550,.add 1171 1555 1550,.add 1172 1566 1550,.add 1173 1566 1550,
  .add 1174 1565 1550,.add 1175 1554 1550,.add 1176 1567 1550,
  .add 1177 1568 1550,.add 1178 1569 1550,.add 1179 1556 1550]

def cropArguments : List Assignment := [
  .add 1420 1500 1550,.add 1421 1557 1550,
  .add 1400 1556 1550,.add 1401 1500 1550,
  .literal 1563 4,.mul 1402 1559 1563,.add 1402 1556 1402,.add 1403 1500 1550,
  .mul 1404 1559 1551,.add 1404 1556 1404,.add 1405 1500 1550,
  .literal 1563 6,.mul 1406 1559 1563,.add 1406 1556 1406,.add 1407 1500 1550]

def finishArguments : List Assignment := [
  .sub 1522 1557 1600,.add 1523 1500 1550,.add 1601 1558 1550]

def paddingProgram (k : ℕ) : Program :=
  sequence (program (allocation k)) (sequence oneProgram (NLAPolynomialTablePadMachine.tablesProgram 6))

def negativeProgram : Program := sequence (program negativeArguments)
  (sequence negativeScalarProgram NLAComplexPolynomialScale.scaleProgram)

def zeroProgram : Program := sequence (program zeroArguments) NLAPolynomialPadCopy.padCopyProgram

def productProgram (k : ℕ) : Program := sequence (program compositionArguments)
  (NLAToomMatrixCompositionMachine.compositionProgram k)

def cropProgram : Program := sequence (program cropArguments)
  (sequence (NLAPolynomialTablePadMachine.tablesProgram 4) (program finishArguments))

def matrixProgram (k : ℕ) : Program := sequence (paddingProgram k)
  (sequence negativeProgram (sequence zeroProgram (sequence (productProgram k) cropProgram)))

theorem allocation_layout (k : ℕ) (s : MachineState) :
    let v := run (allocation k) s
    let W := s.indices 1500+s.indices 1525
    let pad := s.indices 1600+s.indices 1601+2
    let stride := (4+67*k)*W
    v.indices 1550 = 0 ∧ v.indices 1551 = 2 ∧ v.indices 1552 = W ∧
    v.indices 1553 = s.indices 1600+s.indices 1601 ∧ v.indices 1561 = s.indices 1600+s.indices 1601+1 ∧
    v.indices 1554 = pad ∧ v.indices 1555 = pad+12*W ∧ v.indices 1556 = pad+14*W ∧
    v.indices 1559 = stride ∧ v.indices 1557 = pad+14*W+8*stride ∧
    v.indices 1558 = s.indices 1601+2+14*W+8*stride+8*s.indices 1500 ∧
    v.indices 1565 = pad+8*W ∧ v.indices 1566 = pad+10*W ∧
    v.indices 1567 = pad+2*W ∧ v.indices 1568 = pad+4*W ∧ v.indices 1569 = pad+6*W := by
  dsimp only
  simp [allocation,run,applyAssignment,value,destination,Nat.mul_comm,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  omega

theorem allocation_frame (k : ℕ) (s : MachineState) (i : ℕ) (hi : 1500 ≤ i)
    (hScratch : i < 1550 ∨ 1570 ≤ i) : (run (allocation k) s).indices i = s.indices i := by
  apply run_index_outside
  simp [allocation,destination]
  omega

theorem oneProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute oneProgram 4 s = some (oneResult s) ∧ Halted oneProgram (oneResult s) := by
  constructor
  · simp [execute,step,oneProgram,oneResult,hpc]
  · rfl

theorem oneResult_coefficients (s : MachineState) (hNext : s.indices 1561 = s.indices 1553+1) :
    readComplex (oneResult s).memory (s.indices 1553) 0 = (1 : ℂ) := by
  apply Complex.ext <;> simp [readComplex,oneResult,hNext]

theorem oneResult_memory (s : MachineState) (hNext : s.indices 1561 = s.indices 1553+1)
    (x : ℕ) (hx : x < s.indices 1553 ∨ s.indices 1553+2 ≤ x) :
    (oneResult s).memory x = s.memory x := by
  simp [oneResult,Function.update_of_ne (by omega : x ≠ s.indices 1553),
    Function.update_of_ne (by omega : x ≠ s.indices 1561)]

theorem negativeScalarProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute negativeScalarProgram 2 s = some (negativeScalarResult s) ∧
      Halted negativeScalarProgram (negativeScalarResult s) := by
  constructor
  · simp [execute,step,negativeScalarProgram,negativeScalarResult,hpc]
  · rfl

theorem scaledPolynomial_negative (p : Polynomial ℂ) : NLAComplexPolynomialScale.scaledPolynomial p (-1) = -p := by
  ext i
  simp [NLAComplexPolynomialScale.scaledPolynomial_coeff,div_neg,div_one]

def inputPolynomial (a b c d q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => q | _ => 1

def inputSource (s : MachineState) : ℕ → ℕ
  | 0 => s.indices 1600+s.indices 1608
  | 1 => s.indices 1600+s.indices 1608+2*s.indices 1609
  | 2 => s.indices 1600+s.indices 1608+4*s.indices 1609
  | 3 => s.indices 1600+s.indices 1608+6*s.indices 1609
  | 4 => s.indices 1600+s.indices 1524
  | _ => s.indices 1600+s.indices 1601

def inputCount (s : MachineState) (r : ℕ) : ℕ :=
  if r < 4 then s.indices 1609 else if r = 4 then s.indices 1525 else 1

theorem allocation_tables (k : ℕ) (s : MachineState) :
    (run (allocation k) s).indices 1420 = s.indices 1500+s.indices 1525 ∧
    (run (allocation k) s).indices 1421 = s.indices 1600+s.indices 1601+2 ∧
    (∀ r < 6, (run (allocation k) s).indices (1400+2*r) = inputSource s r) ∧
    (∀ r < 6, (run (allocation k) s).indices (1401+2*r) = inputCount s r) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [allocation,run,applyAssignment,value,destination]
  · simp [allocation,run,applyAssignment,value,destination]
  · intro r hr
    interval_cases r <;> simp [allocation,run,applyAssignment,value,destination,inputSource] <;> omega
  · intro r hr
    interval_cases r <;> simp [allocation,run,applyAssignment,value,destination,inputCount]

theorem first_two_outside (base W x : ℕ) (hx : x < base ∨ base+2+12*W ≤ x) :
    x < base ∨ base+2 ≤ x := by omega

theorem paddingProgram_correct (k : ℕ) (a b c d q : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hPositive : 0 < initial.indices 1500)
    (hCount : initial.indices 1609 ≤ initial.indices 1500)
    (hDegrees : ∀ r < 5, (inputPolynomial a b c d q r).degree < (inputCount initial r : WithBot ℕ))
    (hBefore : ∀ r < 5, inputSource initial r+2*inputCount initial r ≤ initial.indices 1600+initial.indices 1601)
    (hWords : ∀ r < 5, ∀ i < inputCount initial r,
      readComplex initial.memory (inputSource initial r) i = (inputPolynomial a b c d q r).coeff i) :
    let W := initial.indices 1500+initial.indices 1525
    let pad := initial.indices 1600+initial.indices 1601+2
    ∃ ticks final, execute (paddingProgram k) ticks initial = some final ∧ Halted (paddingProgram k) final ∧
      final.pc = (program (allocation k)).length+oneProgram.length+283 ∧
      (∀ r < 6, ∀ i < W, readComplex final.memory (pad+2*W*r) i = (inputPolynomial a b c d q r).coeff i) ∧
      (∀ x, x < initial.indices 1600+initial.indices 1601 ∨ pad+12*W ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → final.indices i = (run (allocation k) initial).indices i) ∧
      final.indices 1420 = W ∧ final.indices 1421 = pad ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 114*W+255 := by
  dsimp only
  let W := initial.indices 1500+initial.indices 1525
  let pad := initial.indices 1600+initial.indices 1601+2
  let ready := run (allocation k) initial
  let written := oneResult {ready with pc := 0}
  obtain ⟨countA,outA,sourceA,countsA⟩ := allocation_tables k initial
  have next : ready.indices 1561 = ready.indices 1553+1 := by
    change (run (allocation k) initial).indices 1561 = (run (allocation k) initial).indices 1553+1
    rw [(allocation_layout k initial).2.2.2.2.1,(allocation_layout k initial).2.2.2.1]
  have oneBase : ready.indices 1553 = initial.indices 1600+initial.indices 1601 := (allocation_layout k initial).2.2.2.1
  have counts (r : ℕ) (hr : r < 6) : written.indices (1401+2*r) ≤ W := by
    change ready.indices (1401+2*r) ≤ W
    rw [countsA r hr]
    interval_cases r <;> simp [inputCount] <;> dsimp [W] <;> omega
  have degrees (r : ℕ) (hr : r < 6) :
      (inputPolynomial a b c d q r).degree < (written.indices (1401+2*r) : WithBot ℕ) := by
    change _ < (ready.indices (1401+2*r) : WithBot ℕ)
    rw [countsA r hr]
    by_cases hr5 : r < 5
    · exact hDegrees r hr5
    · have r5 : r = 5 := by omega
      subst r
      simp [inputPolynomial,inputCount]
  have before (r : ℕ) (hr : r < 6) :
      written.indices (1400+2*r)+2*written.indices (1401+2*r) ≤ pad := by
    change ready.indices (1400+2*r)+2*ready.indices (1401+2*r) ≤ pad
    rw [sourceA r hr,countsA r hr]
    by_cases hr5 : r < 5
    · exact (hBefore r hr5).trans (by dsimp [pad];omega)
    · have r5 : r = 5 := by omega
      subst r
      simp [inputSource,inputCount,pad]
  have words (r : ℕ) (hr : r < 6) (i : ℕ) (hi : i < written.indices (1401+2*r)) :
      readComplex written.memory (written.indices (1400+2*r)) i = (inputPolynomial a b c d q r).coeff i := by
    change i < ready.indices (1401+2*r) at hi
    rw [countsA r hr] at hi
    change readComplex written.memory (ready.indices (1400+2*r)) i = _
    rw [sourceA r hr]
    by_cases hr5 : r < 5
    · have oldReal : written.memory (inputSource initial r+2*i) = initial.memory (inputSource initial r+2*i) := by
        exact (oneResult_memory {ready with pc := 0} next (inputSource initial r+2*i)
          (Or.inl (by change inputSource initial r+2*i < ready.indices 1553;rw [oneBase];have hb := hBefore r hr5;omega))).trans
            (congrFun (run_memory (allocation k) initial) _)
      have oldImag : written.memory (inputSource initial r+2*i+1) = initial.memory (inputSource initial r+2*i+1) := by
        exact (oneResult_memory {ready with pc := 0} next (inputSource initial r+2*i+1)
          (Or.inl (by change inputSource initial r+2*i+1 < ready.indices 1553;rw [oneBase];have hb := hBefore r hr5;omega))).trans
            (congrFun (run_memory (allocation k) initial) _)
      have preserved : readComplex written.memory (inputSource initial r) i = readComplex initial.memory (inputSource initial r) i := by
        apply Complex.ext
        · exact oldReal
        · exact oldImag
      exact preserved.trans (hWords r hr5 i hi)
    · have r5 : r = 5 := by omega
      subst r
      have i0 : i = 0 := by simpa [inputCount] using hi
      subst i
      have hOne := oneResult_coefficients {ready with pc := 0} next
      change readComplex written.memory (ready.indices 1553) 0 = (1 : ℂ) at hOne
      rw [oneBase] at hOne
      simpa only [inputSource,inputPolynomial,coeff_one_zero] using hOne
  obtain ⟨tp,v,ep,sp,pcP,coeffP,memP,ixP,regP,costP⟩ :=
    NLAPolynomialTablePadMachine.tablesProgram_correct 6 W pad (inputPolynomial a b c d q)
      {written with pc := 0} rfl (by decide) countA outA counts degrees before words
  obtain ⟨eo,so⟩ := oneProgram_correct {ready with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct (allocation k) initial hpc
  have tail := sequence_execute oneProgram (NLAPolynomialTablePadMachine.tablesProgram 6) 4 tp
    {ready with pc := 0} written v eo so ep sp
  have all := sequence_execute (program (allocation k)) (sequence oneProgram (NLAPolynomialTablePadMachine.tablesProgram 6))
    (allocation k).length (4+1+tp) initial ready (relocateState oneProgram.length v) ea sa tail.1 tail.2
  refine ⟨(allocation k).length+1+(4+1+tp),_,all.1,all.2,?_,coeffP,?_,?_,?_,?_,?_,?_⟩
  · simp [relocateState,program_length,pcP,Nat.add_assoc]
  · intro x hx
    have hxPad : x < pad ∨ pad+2*W*6 ≤ x := by dsimp [pad] at hx ⊢;omega
    have hxOne : x < ready.indices 1553 ∨ ready.indices 1553+2 ≤ x := by
      rw [oneBase]
      exact first_two_outside _ W x hx
    change v.memory x = initial.memory x
    rw [memP x hxPad]
    exact (oneResult_memory {ready with pc := 0} next x hxOne).trans (congrFun (run_memory (allocation k) initial) x)
  · intro i hi
    exact ixP i (by omega) (by omega) (by omega)
  · exact (ixP 1420 (by decide) (by decide) (by decide)).trans countA
  · exact (ixP 1421 (by decide) (by decide) (by decide)).trans outA
  · intro i hi
    have old : written.registers i = initial.registers i := by
      change (Function.update ready.registers 0 0) i = initial.registers i
      rw [Function.update_of_ne (by omega : i ≠ 0)]
      exact congrFun (run_reals (allocation k) initial) i
    exact (regP i hi).trans old
  · change tp ≤ 6*(19*W+34)+1 at costP
    simp only [allocation,List.length_cons,List.length_nil] at ⊢
    omega

theorem negativeProgram_correct (W base : ℕ) (q : Polynomial ℂ) (hq : q.degree < (W : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0) (hZero : initial.indices 1550 = 0)
    (hW : initial.indices 1552 = W) (hBase : initial.indices 1565 = base)
    (hWords : ∀ i < W, readComplex initial.memory base i = q.coeff i) :
    ∃ final, execute negativeProgram (18*W+13) initial = some final ∧ Halted negativeProgram final ∧
      final.pc = 30 ∧ (∀ i < W, readComplex final.memory base i = (-q).coeff i) ∧
      (∀ x, x < base ∨ base+2*W ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) := by
  let ready := run negativeArguments initial
  let loaded := negativeScalarResult {ready with pc := 0}
  have baseR : ready.indices 15 = base := by simp [ready,negativeArguments,run,applyAssignment,value,destination,hZero,hBase]
  have countR : ready.indices 16 = W := by simp [ready,negativeArguments,run,applyAssignment,value,destination,hZero,hW]
  obtain ⟨v,es,ss,pcS,countS,ptrS,loopS,scalarS,coeffS,degreeS,recoveryS,memS,ixS,regS,nS,dS⟩ :=
    NLAComplexPolynomialScale.scaleProgram_correct W base q (-1) {loaded with pc := 0} rfl baseR countR
      (by apply Complex.ext <;> simp [NLAPolynomialDegree.leadingValue,loaded,negativeScalarResult])
      (Or.inr (by norm_num)) hq (by
        intro i hi
        change readComplex ready.memory base i = q.coeff i
        rw [show ready.memory = initial.memory from run_memory _ _]
        exact hWords i hi)
  rw [scaledPolynomial_negative] at coeffS
  obtain ⟨el,sl⟩ := negativeScalarProgram_correct {ready with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct negativeArguments initial hpc
  have tail := sequence_execute negativeScalarProgram NLAComplexPolynomialScale.scaleProgram 2 (18*W+7)
    {ready with pc := 0} loaded v el sl es ss
  have all := sequence_execute (program negativeArguments) (sequence negativeScalarProgram NLAComplexPolynomialScale.scaleProgram)
    2 (2+1+(18*W+7)) initial ready (relocateState negativeScalarProgram.length v) ea sa tail.1 tail.2
  have ticks : 2+1+(2+1+(18*W+7)) = 18*W+13 := by omega
  rw [ticks] at all
  refine ⟨_,all.1,all.2,?_,coeffS,?_,?_,?_⟩
  · simp [relocateState,program_length,negativeArguments,negativeScalarProgram,pcS]
  · simpa [relocateState,loaded,negativeScalarResult,ready,run_memory] using memS
  · intro i hi
    change v.indices i = initial.indices i
    rw [ixS i (by omega)]
    change ready.indices i = initial.indices i
    apply run_index_outside
    simp [negativeArguments,destination]
    omega
  · intro i hi
    change v.registers i = initial.registers i
    rw [regS i (by omega)]
    simp [loaded,negativeScalarResult,Function.update_of_ne (by omega : i ≠ 8),
      Function.update_of_ne (by omega : i ≠ 9),ready,run_reals]

theorem zeroProgram_correct (W base : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hZero : initial.indices 1550 = 0) (hW : initial.indices 1552 = W) (hBase : initial.indices 1555 = base) :
    ∃ ticks final, execute zeroProgram ticks initial = some final ∧ Halted zeroProgram final ∧
      final.pc = 45 ∧ (∀ i < W, readComplex final.memory base i = (0 : ℂ)) ∧
      (∀ x, x < base ∨ base+2*W ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 19*W+32 := by
  let ready := run zeroArguments initial
  have countR : ready.indices 0 = W := by simp [ready,zeroArguments,run,applyAssignment,value,destination,hZero,hW]
  have emptyR : ready.indices 1 = 0 := by simp [ready,zeroArguments,run,applyAssignment,value,destination]
  have sourceR : ready.indices 16 = 0 := by simp [ready,zeroArguments,run,applyAssignment,value,destination]
  have baseR : ready.indices 17 = base := by simp [ready,zeroArguments,run,applyAssignment,value,destination,hZero,hBase]
  obtain ⟨tp,v,ep,sp,pcP,outP,costP⟩ := NLAPolynomialPadCopy.padCopyProgram_correct W 0 0 base 0
    (by omega) (Or.inl rfl) {ready with pc := 0} rfl countR emptyR sourceR baseR (by intro i hi;omega)
  obtain ⟨ea,sa,pcA⟩ := program_correct zeroArguments initial hpc
  have all := sequence_execute (program zeroArguments) NLAPolynomialPadCopy.padCopyProgram 4 tp initial ready v ea sa ep sp
  refine ⟨4+1+tp,_,all.1,all.2,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,zeroArguments,pcP]
  · intro i hi
    simpa [relocateState,NLANewtonReciprocal.truncate_zero_count] using outP.coefficients i hi
  · simpa [relocateState,ready,run_memory] using outP.memory
  · intro i hi
    change v.indices i = initial.indices i
    rw [outP.indices i (by omega)]
    change ready.indices i = initial.indices i
    apply run_index_outside
    simp [zeroArguments,destination]
    omega
  · intro i hi
    exact (outP.registers i hi).trans (congrFun (run_reals zeroArguments initial) i)

theorem productProgram_correct (k W pad : ℕ) (hk : 2 ≤ k) (hPositive : 0 < W)
    (a b c d q : Polynomial ℂ)
    (ha : a.degree < (W : WithBot ℕ)) (hb : b.degree < (W : WithBot ℕ))
    (hc : c.degree < (W : WithBot ℕ)) (hd : d.degree < (W : WithBot ℕ))
    (hq : q.degree < (W : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc = 0)
    (hLayout : initial.indices 1550 = 0 ∧ initial.indices 1552 = W ∧ initial.indices 1554 = pad ∧
      initial.indices 1555 = pad+12*W ∧ initial.indices 1556 = pad+14*W ∧
      initial.indices 1565 = pad+8*W ∧ initial.indices 1566 = pad+10*W ∧
      initial.indices 1567 = pad+2*W ∧ initial.indices 1568 = pad+4*W ∧ initial.indices 1569 = pad+6*W)
    (hWords : ∀ r < 4, ∀ i < W, readComplex initial.memory (pad+2*W*r) i = (inputPolynomial a b c d q r).coeff i)
    (hNegative : ∀ i < W, readComplex initial.memory (pad+8*W) i = (-q).coeff i)
    (hOne : ∀ i < W, readComplex initial.memory (pad+10*W) i = (1 : Polynomial ℂ).coeff i)
    (hZero : ∀ i < W, readComplex initial.memory (pad+12*W) i = (0 : ℂ)) :
    let out := pad+14*W
    let stride := (4+67*k)*W
    ∃ ticks final, execute (productProgram k) ticks initial = some final ∧ Halted (productProgram k) final ∧
      final.pc = 23+2*(NLAToomMatrixApplyMachine.matrixProgram k).length ∧
      (∀ i < 2*W-1, readComplex final.memory out i = c.coeff i) ∧
      (∀ i < 2*W-1, readComplex final.memory (out+2*stride) i = (a-q*c).coeff i) ∧
      (∀ i < 2*W-1, readComplex final.memory (out+4*stride) i = d.coeff i) ∧
      (∀ i < 2*W-1, readComplex final.memory (out+6*stride) i = (b-q*d).coeff i) ∧
      (∀ x, x < out ∨ out+8*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k W+88*(2*W-1)+183 := by
  dsimp only
  obtain ⟨zeroI,wI,padI,zeroBaseI,outI,negI,oneI,bI,cI,dI⟩ := hLayout
  let ready := run compositionArguments initial
  have memoryR : ready.memory = initial.memory := run_memory _ _
  have values : ready.indices 1170 = W ∧ ready.indices 1171 = pad+12*W ∧
      ready.indices 1172 = pad+10*W ∧ ready.indices 1173 = pad+10*W ∧
      ready.indices 1174 = pad+8*W ∧ ready.indices 1175 = pad ∧
      ready.indices 1176 = pad+2*W ∧ ready.indices 1177 = pad+4*W ∧
      ready.indices 1178 = pad+6*W ∧ ready.indices 1179 = pad+14*W := by
    simp [ready,compositionArguments,run,applyAssignment,value,destination,zeroI,wI,padI,zeroBaseI,outI,negI,oneI,bI,cI,dI]
  obtain ⟨countR,asR,bsR,csR,dsR,esR,fsR,gsR,hsR,outR⟩ := values
  obtain ⟨tm,v,em,sm,pcM,countM,outM,strideM,lastM,coeff00,coeff10,coeff01,coeff11,memM,ixM,regM,costM⟩ :=
    NLAToomMatrixCompositionMachine.compositionProgram_correct k hk W
      (pad+12*W) (pad+10*W) (pad+10*W) (pad+8*W) pad (pad+2*W) (pad+4*W) (pad+6*W) (pad+14*W)
      hPositive (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      0 1 1 (-q) a b c d (by simp) (by simpa using hPositive) (by simpa using hPositive) (by simpa using hq)
      ha hb hc hd {ready with pc := 0} rfl countR asR bsR csR dsR esR fsR gsR hsR outR
      (by intro i hi;change readComplex ready.memory (pad+12*W) i = _;rw [memoryR];simpa using hZero i hi)
      (by intro i hi;change readComplex ready.memory (pad+10*W) i = _;rw [memoryR];exact hOne i hi)
      (by intro i hi;change readComplex ready.memory (pad+10*W) i = _;rw [memoryR];exact hOne i hi)
      (by intro i hi;change readComplex ready.memory (pad+8*W) i = _;rw [memoryR];exact hNegative i hi)
      (by intro i hi;change readComplex ready.memory pad i = _;rw [memoryR];simpa [inputPolynomial] using hWords 0 (by decide) i hi)
      (by intro i hi;change readComplex ready.memory (pad+2*W) i = _;rw [memoryR];simpa [inputPolynomial] using hWords 1 (by decide) i hi)
      (by intro i hi;change readComplex ready.memory (pad+4*W) i = _;rw [memoryR];simpa [inputPolynomial,show 2*W*2 = 4*W by ring] using hWords 2 (by decide) i hi)
      (by intro i hi;change readComplex ready.memory (pad+6*W) i = _;rw [memoryR];simpa [inputPolynomial,show 2*W*3 = 6*W by ring] using hWords 3 (by decide) i hi)
  obtain ⟨ea,sa,pcA⟩ := program_correct compositionArguments initial hpc
  have all := sequence_execute (program compositionArguments) (NLAToomMatrixCompositionMachine.compositionProgram k)
    10 tm initial ready v ea sa em sm
  refine ⟨10+1+tm,_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,compositionArguments,pcM]
    omega
  · simpa [relocateState] using coeff00
  · simpa [relocateState,sub_eq_add_neg] using coeff10
  · simpa [relocateState] using coeff01
  · simpa [relocateState,sub_eq_add_neg] using coeff11
  · simpa [relocateState,ready,run_memory] using memM
  · intro i hi
    change v.indices i = initial.indices i
    rw [ixM i (by omega)]
    apply run_index_outside
    simp [compositionArguments,destination]
    omega
  · intro i hi
    exact (regM i hi).trans (congrFun (run_reals compositionArguments initial) i)

def cropSource (out stride : ℕ) : ℕ → ℕ
  | 0 => out | 1 => out+4*stride | 2 => out+2*stride | _ => out+6*stride

def outputPolynomial (a b c d q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => c | 1 => d | 2 => a-q*c | _ => b-q*d

theorem cropArguments_values (initial : MachineState) (P out stride target : ℕ)
    (hZero : initial.indices 1550 = 0) (hTwo : initial.indices 1551 = 2)
    (hP : initial.indices 1500 = P) (hOut : initial.indices 1556 = out)
    (hStride : initial.indices 1559 = stride) (hTarget : initial.indices 1557 = target) :
    let v := run cropArguments initial
    v.indices 1420 = P ∧ v.indices 1421 = target ∧
      (∀ r < 4, v.indices (1400+2*r) = cropSource out stride r) ∧
      (∀ r < 4, v.indices (1401+2*r) = P) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp [cropArguments,run,applyAssignment,value,destination,hZero,hP]
  · simp [cropArguments,run,applyAssignment,value,destination,hZero,hTarget]
  · intro r hr
    interval_cases r <;> simp [cropArguments,run,applyAssignment,value,destination,hZero,hTwo,hOut,hStride,cropSource] <;> omega
  · intro r hr
    interval_cases r <;> simp [cropArguments,run,applyAssignment,value,destination,hZero,hP]

theorem cropArguments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h63 : i ≠ 1563) :
    (run cropArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [cropArguments,destination]
  omega

theorem finishArguments_values (s : MachineState) (hZero : s.indices 1550 = 0) :
    (run finishArguments s).indices 1522 = s.indices 1557-s.indices 1600 ∧
      (run finishArguments s).indices 1523 = s.indices 1500 ∧
      (run finishArguments s).indices 1601 = s.indices 1558 := by
  simp [finishArguments,run,applyAssignment,value,destination,hZero]

theorem finishArguments_frame (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (h22 : i ≠ 1522) (h23 : i ≠ 1523) (h1 : i ≠ 1601) :
    (run finishArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [finishArguments,destination]
  omega

theorem cropProgram_correct (P out stride target arena frontier : ℕ) (p : ℕ → Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hZero : initial.indices 1550 = 0)
    (hTwo : initial.indices 1551 = 2) (hP : initial.indices 1500 = P)
    (hOut : initial.indices 1556 = out) (hStride : initial.indices 1559 = stride)
    (hTarget : initial.indices 1557 = target) (hArena : initial.indices 1600 = arena)
    (hFront : initial.indices 1558 = frontier)
    (hBefore : ∀ r < 4, cropSource out stride r+2*P ≤ target)
    (hWords : ∀ r < 4, ∀ i < P, readComplex initial.memory (cropSource out stride r) i = (p r).coeff i) :
    ∃ ticks final, execute cropProgram ticks initial = some final ∧ Halted cropProgram final ∧ final.pc = 209 ∧
      (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (p r).coeff i) ∧
      final.indices 1522 = target-arena ∧ final.indices 1523 = P ∧ final.indices 1601 = frontier ∧
      (∀ x, x < target ∨ target+8*P ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1563 → i ≠ 1522 → i ≠ 1523 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 76*P+157 := by
  let ready := run cropArguments initial
  obtain ⟨countA,targetA,sourceA,countsA⟩ := cropArguments_values initial P out stride target hZero hTwo hP hOut hStride hTarget
  obtain ⟨tp,v,ep,sp,pcP,coeffP,memP,ixP,regP,costP⟩ :=
    NLAPolynomialTablePadMachine.tablesProgram_correct 4 P target (fun r => NLANewtonReciprocal.truncate P (p r))
      {ready with pc := 0} rfl (by decide) countA targetA
      (by intro r hr;rw [countsA r hr])
      (by intro r hr;rw [countsA r hr];exact NLANewtonReciprocal.truncate_degree P (p r))
      (by intro r hr;rw [sourceA r hr,countsA r hr];exact hBefore r hr)
      (by
        intro r hr i hi
        change i < ready.indices (1401+2*r) at hi
        rw [countsA r hr] at hi
        change readComplex ready.memory (ready.indices (1400+2*r)) i = _
        rw [sourceA r hr,NLANewtonReciprocal.truncate_coeff_below P (p r) i hi]
        have hm : ready.memory = initial.memory := run_memory _ _
        rw [hm]
        exact hWords r hr i hi)
  have oldNat (i : ℕ) (hi : 1500 ≤ i) (h63 : i ≠ 1563) : v.indices i = initial.indices i :=
    (ixP i (by omega) (by omega) (by omega)).trans (cropArguments_frame initial i hi h63)
  let result := run finishArguments {v with pc := 0}
  have zeroV : v.indices 1550 = 0 := (oldNat 1550 (by decide) (by decide)).trans hZero
  obtain ⟨matrixF,countF,frontF⟩ := finishArguments_values {v with pc := 0} zeroV
  have matrixResult : result.indices 1522 = target-arena := by
    change result.indices 1522 = _ at matrixF
    rw [oldNat 1557 (by decide) (by decide),oldNat 1600 (by decide) (by decide),hTarget,hArena] at matrixF
    exact matrixF
  have countResult : result.indices 1523 = P := countF.trans ((oldNat 1500 (by decide) (by decide)).trans hP)
  have frontResult : result.indices 1601 = frontier := frontF.trans ((oldNat 1558 (by decide) (by decide)).trans hFront)
  obtain ⟨ef,sf,pcF⟩ := program_correct finishArguments {v with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct cropArguments initial hpc
  have tail := sequence_execute (NLAPolynomialTablePadMachine.tablesProgram 4) (program finishArguments) tp 3
    {ready with pc := 0} v result ep sp ef sf
  have all := sequence_execute (program cropArguments)
    (sequence (NLAPolynomialTablePadMachine.tablesProgram 4) (program finishArguments)) 15 (tp+1+3)
    initial ready (relocateState (NLAPolynomialTablePadMachine.tablesProgram 4).length result) ea sa tail.1 tail.2
  refine ⟨15+1+(tp+1+3),_,all.1,all.2,?_,?_,matrixResult,countResult,frontResult,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,cropArguments,NLAPolynomialTablePadMachine.tablesProgram_length,
      result,run_pc,finishArguments]
  · intro r hr i hi
    change readComplex result.memory (target+2*P*r) i = _
    rw [show result.memory = v.memory from run_memory _ _]
    exact (coeffP r hr i hi).trans (NLANewtonReciprocal.truncate_coeff_below P (p r) i hi)
  · intro x hx
    change result.memory x = initial.memory x
    rw [show result.memory = v.memory from run_memory _ _]
    exact (memP x (by omega)).trans (congrFun (run_memory cropArguments initial) x)
  · intro i hi h63 h22 h23 h1
    change result.indices i = initial.indices i
    exact (finishArguments_frame {v with pc := 0} i hi h22 h23 h1).trans (oldNat i hi h63)
  · intro i hi
    change result.registers i = initial.registers i
    rw [show result.registers = v.registers from run_reals _ _]
    exact (regP i hi).trans (congrFun (run_reals cropArguments initial) i)

theorem readComplex_before (original final : ℕ → ℝ) (base count bound i : ℕ)
    (hi : i < count) (hEnd : base+2*count ≤ bound)
    (hFrame : ∀ x, x < bound → final x = original x) :
    readComplex final base i = readComplex original base i := by
  apply Complex.ext
  · change final (base+2*i) = original (base+2*i)
    exact hFrame _ (by omega)
  · change final (base+2*i+1) = original (base+2*i+1)
    exact hFrame _ (by omega)

theorem readComplex_after (original final : ℕ → ℝ) (base bound i : ℕ)
    (hBase : bound ≤ base) (hFrame : ∀ x, bound ≤ x → final x = original x) :
    readComplex final base i = readComplex original base i := by
  apply Complex.ext
  · change final (base+2*i) = original (base+2*i)
    exact hFrame _ (by omega)
  · change final (base+2*i+1) = original (base+2*i+1)
    exact hFrame _ (by omega)

theorem stage_lengths (k : ℕ) :
    (paddingProgram k).length = 334 ∧ negativeProgram.length = 31 ∧ zeroProgram.length = 46 ∧
      (productProgram k).length = 24+2*(NLAToomMatrixApplyMachine.matrixProgram k).length ∧
      cropProgram.length = 210 ∧ (matrixProgram k).length = 645+2*(NLAToomMatrixApplyMachine.matrixProgram k).length := by
  simp [paddingProgram,negativeProgram,zeroProgram,productProgram,cropProgram,matrixProgram,
    NLAPolynomialFirstReturn.sequence_length,program_length,allocation,oneProgram,negativeArguments,
    negativeScalarProgram,NLAComplexPolynomialScale.scaleProgram_length,zeroArguments,
    NLAPolynomialPadCopy.padCopyProgram_length,compositionArguments,
    NLAToomMatrixCompositionMachine.compositionProgram_length,cropArguments,finishArguments,
    NLAPolynomialTablePadMachine.tablesProgram_length]
  omega

theorem arena_windows (arena front W P stride x : ℕ)
    (hx : x < arena+front ∨ arena+(front+2+14*W+8*stride+8*P) ≤ x) :
    let pad := arena+front+2
    let out := pad+14*W
    let target := out+8*stride
    (x < target ∨ target+8*P ≤ x) ∧ (x < out ∨ out+8*stride ≤ x) ∧
      (x < pad+12*W ∨ pad+12*W+2*W ≤ x) ∧
      (x < pad+8*W ∨ pad+8*W+2*W ≤ x) ∧
      (x < arena+front ∨ pad+12*W ≤ x) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem composed_clock_bound (W P clock tp tz tm tc : ℕ)
    (hp : tp ≤ 114*W+255) (hz : tz ≤ 19*W+32)
    (hm : tm ≤ 8*clock+88*(2*W-1)+183) (hc : tc ≤ 76*P+157) :
    tp+1+(18*W+13+1+(tz+1+(tm+1+tc))) ≤ 8*clock+151*W+88*(2*W-1)+76*P+644 := by omega

theorem matrixProgram_correct (k : ℕ) (hk : 2 ≤ k) (a b c d q : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hPositive : 0 < initial.indices 1500)
    (hCount : initial.indices 1609 ≤ initial.indices 1500)
    (hDegrees : ∀ r < 5, (inputPolynomial a b c d q r).degree < (inputCount initial r : WithBot ℕ))
    (hBefore : ∀ r < 5, inputSource initial r+2*inputCount initial r ≤ initial.indices 1600+initial.indices 1601)
    (hWords : ∀ r < 5, ∀ i < inputCount initial r,
      readComplex initial.memory (inputSource initial r) i = (inputPolynomial a b c d q r).coeff i) :
    let P := initial.indices 1500
    let W := P+initial.indices 1525
    let pad := initial.indices 1600+initial.indices 1601+2
    let out := pad+14*W
    let stride := (4+67*k)*W
    let target := out+8*stride
    let frontier := initial.indices 1601+2+14*W+8*stride+8*P
    ∃ ticks final, execute (matrixProgram k) ticks initial = some final ∧ Halted (matrixProgram k) final ∧
      final.pc = (matrixProgram k).length-1 ∧
      (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (outputPolynomial a b c d q r).coeff i) ∧
      final.indices 1522 = target-initial.indices 1600 ∧ final.indices 1523 = P ∧ final.indices 1601 = frontier ∧
      (∀ x, x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+frontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → (i < 1550 ∨ 1570 ≤ i) → i ≠ 1522 → i ≠ 1523 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k W+151*W+88*(2*W-1)+76*P+644 := by
  dsimp only
  let P := initial.indices 1500
  let W := P+initial.indices 1525
  let pad := initial.indices 1600+initial.indices 1601+2
  let out := pad+14*W
  let stride := (4+67*k)*W
  let target := out+8*stride
  let frontier := initial.indices 1601+2+14*W+8*stride+8*P
  have positiveW : 0 < W := by dsimp [W,P];omega
  have parentW : P ≤ W := Nat.le_add_right _ _
  have degreeW (r : ℕ) (hr : r < 5) : (inputPolynomial a b c d q r).degree < (W : WithBot ℕ) := by
    apply (hDegrees r hr).trans_le
    have bound : inputCount initial r ≤ W := by
      interval_cases r <;> simp [inputCount] <;> dsimp [W,P] <;> omega
    exact_mod_cast bound
  have layout := allocation_layout k initial
  dsimp only at layout
  obtain ⟨zeroA,twoA,wA,oneA,nextA,padA,zeroBaseA,outA,strideA,targetA,frontA,negA,onePadA,bA,cA,dA⟩ := layout
  obtain ⟨tp,vp,ep,sp,pcP,coeffP,memP,metaP,_countPad,_targetPad,regP,costP⟩ :=
    paddingProgram_correct k a b c d q initial hpc hPositive hCount hDegrees hBefore hWords
  have zP : vp.indices 1550 = 0 := (metaP 1550 (by decide)).trans zeroA
  have wP : vp.indices 1552 = W := (metaP 1552 (by decide)).trans wA
  have negP : vp.indices 1565 = pad+8*W := (metaP 1565 (by decide)).trans negA
  have quotientWords : ∀ i < W, readComplex vp.memory (pad+8*W) i = q.coeff i := by
    intro i hi
    have h := coeffP 4 (by decide) i hi
    change readComplex vp.memory (pad+2*W*4) i = q.coeff i at h
    rw [show pad+2*W*4 = pad+8*W by ring] at h
    exact h
  obtain ⟨vn,en,sn,pcN,coeffN,memN,metaN,regN⟩ := negativeProgram_correct W (pad+8*W) q
    (by simpa [inputPolynomial] using degreeW 4 (by decide)) {vp with pc := 0} rfl zP wP negP
    quotientWords
  have metaNP (i : ℕ) (hi : 1500 ≤ i) : vn.indices i = (run (allocation k) initial).indices i :=
    (metaN i hi).trans (metaP i hi)
  have oldRowsN (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < W) :
      readComplex vn.memory (pad+2*W*r) i = (inputPolynomial a b c d q r).coeff i := by
    have before : pad+2*W*r+2*W ≤ pad+8*W := by interval_cases r <;> omega
    exact (readComplex_before vp.memory vn.memory (pad+2*W*r) W (pad+8*W) i hi before
      (fun x hx => memN x (Or.inl hx))).trans (coeffP r (by omega) i hi)
  have oneN (i : ℕ) (hi : i < W) : readComplex vn.memory (pad+10*W) i = (1 : Polynomial ℂ).coeff i := by
    have old := readComplex_after vp.memory vn.memory (pad+10*W) (pad+8*W+2*W) i (by omega)
      (fun x hx => memN x (Or.inr hx))
    have original : readComplex vp.memory (pad+10*W) i = (1 : Polynomial ℂ).coeff i := by
      have h := coeffP 5 (by decide) i hi
      change readComplex vp.memory (pad+2*W*5) i = (1 : Polynomial ℂ).coeff i at h
      rw [show pad+2*W*5 = pad+10*W by ring] at h
      exact h
    exact old.trans original
  obtain ⟨tz,vz,ez,sz,pcZ,coeffZ,memZ,metaZ,regZ,costZ⟩ := zeroProgram_correct W (pad+12*W)
    {vn with pc := 0} rfl ((metaNP 1550 (by decide)).trans zeroA)
    ((metaNP 1552 (by decide)).trans wA) ((metaNP 1555 (by decide)).trans zeroBaseA)
  have metaZP (i : ℕ) (hi : 1500 ≤ i) : vz.indices i = (run (allocation k) initial).indices i :=
    (metaZ i hi).trans (metaNP i hi)
  have survivedZ (base i : ℕ) (hi : i < W) (hEnd : base+2*W ≤ pad+12*W) :
      readComplex vz.memory base i = readComplex vn.memory base i :=
    readComplex_before vn.memory vz.memory base W (pad+12*W) i hi hEnd (fun x hx => memZ x (Or.inl hx))
  have rowsZ (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < W) :
      readComplex vz.memory (pad+2*W*r) i = (inputPolynomial a b c d q r).coeff i :=
    (survivedZ _ i hi (by interval_cases r <;> omega)).trans (oldRowsN r hr i hi)
  have negativeZ (i : ℕ) (hi : i < W) : readComplex vz.memory (pad+8*W) i = (-q).coeff i :=
    (survivedZ _ i hi (by omega)).trans (coeffN i hi)
  have oneZ (i : ℕ) (hi : i < W) : readComplex vz.memory (pad+10*W) i = (1 : Polynomial ℂ).coeff i :=
    (survivedZ _ i hi (by omega)).trans (oneN i hi)
  have productLayout : vz.indices 1550 = 0 ∧ vz.indices 1552 = W ∧ vz.indices 1554 = pad ∧
      vz.indices 1555 = pad+12*W ∧ vz.indices 1556 = out ∧
      vz.indices 1565 = pad+8*W ∧ vz.indices 1566 = pad+10*W ∧
      vz.indices 1567 = pad+2*W ∧ vz.indices 1568 = pad+4*W ∧ vz.indices 1569 = pad+6*W :=
    ⟨(metaZP 1550 (by decide)).trans zeroA,(metaZP 1552 (by decide)).trans wA,
     (metaZP 1554 (by decide)).trans padA,(metaZP 1555 (by decide)).trans zeroBaseA,
     (metaZP 1556 (by decide)).trans outA,(metaZP 1565 (by decide)).trans negA,
     (metaZP 1566 (by decide)).trans onePadA,(metaZP 1567 (by decide)).trans bA,
     (metaZP 1568 (by decide)).trans cA,(metaZP 1569 (by decide)).trans dA⟩
  obtain ⟨tm,vm,em,sm,pcM,c00,c10,c01,c11,memM,metaM,regM,costM⟩ :=
    productProgram_correct k W pad hk positiveW a b c d q
      (by simpa [inputPolynomial] using degreeW 0 (by decide))
      (by simpa [inputPolynomial] using degreeW 1 (by decide))
      (by simpa [inputPolynomial] using degreeW 2 (by decide))
      (by simpa [inputPolynomial] using degreeW 3 (by decide))
      (by simpa [inputPolynomial] using degreeW 4 (by decide))
      {vz with pc := 0} rfl productLayout rowsZ negativeZ oneZ coeffZ
  have metaMP (i : ℕ) (hi : 1500 ≤ i) : vm.indices i = (run (allocation k) initial).indices i :=
    (metaM i hi).trans (metaZP i hi)
  have parentStride : P ≤ stride := by
    have h : W ≤ stride := by dsimp [stride];rw [Nat.add_mul];omega
    omega
  have inputsBefore (r : ℕ) (hr : r < 4) : cropSource out stride r+2*P ≤ target := by
    dsimp [target]
    interval_cases r <;> simp [cropSource] <;> omega
  have inputWords (r : ℕ) (hr : r < 4) (i : ℕ) (hi : i < P) :
      readComplex vm.memory (cropSource out stride r) i = (outputPolynomial a b c d q r).coeff i := by
    have hi' : i < 2*W-1 := by omega
    interval_cases r
    · simpa [cropSource,outputPolynomial] using c00 i hi'
    · simpa [cropSource,outputPolynomial] using c01 i hi'
    · simpa [cropSource,outputPolynomial] using c10 i hi'
    · simpa [cropSource,outputPolynomial] using c11 i hi'
  obtain ⟨tc,vc,ec,sc,pcC,coeffC,ptrC,countC,frontC,memC,metaC,regC,costC⟩ :=
    cropProgram_correct P out stride target (initial.indices 1600) frontier (outputPolynomial a b c d q)
      {vm with pc := 0} rfl ((metaMP 1550 (by decide)).trans zeroA) ((metaMP 1551 (by decide)).trans twoA)
      ((metaMP 1500 (by decide)).trans (allocation_frame k initial 1500 (by decide) (Or.inl (by decide))))
      ((metaMP 1556 (by decide)).trans outA) ((metaMP 1559 (by decide)).trans strideA)
      ((metaMP 1557 (by decide)).trans targetA)
      ((metaMP 1600 (by decide)).trans (allocation_frame k initial 1600 (by decide) (Or.inr (by decide))))
      ((metaMP 1558 (by decide)).trans frontA) inputsBefore inputWords
  have last := sequence_execute (productProgram k) cropProgram tm tc {vz with pc := 0} vm vc em sm ec sc
  have lastZ := sequence_execute zeroProgram (sequence (productProgram k) cropProgram) tz (tm+1+tc)
    {vn with pc := 0} vz (relocateState (productProgram k).length vc) ez sz last.1 last.2
  have lastN := sequence_execute negativeProgram (sequence zeroProgram (sequence (productProgram k) cropProgram))
    (18*W+13) (tz+1+(tm+1+tc)) {vp with pc := 0} vn
    (relocateState zeroProgram.length (relocateState (productProgram k).length vc)) en sn lastZ.1 lastZ.2
  have all := sequence_execute (paddingProgram k)
    (sequence negativeProgram (sequence zeroProgram (sequence (productProgram k) cropProgram)))
    tp (18*W+13+1+(tz+1+(tm+1+tc))) initial vp
    (relocateState negativeProgram.length (relocateState zeroProgram.length (relocateState (productProgram k).length vc)))
    ep sp lastN.1 lastN.2
  refine ⟨tp+1+(18*W+13+1+(tz+1+(tm+1+tc))),_,all.1,all.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨lenP,lenN,lenZ,lenM,lenC,lenAll⟩ := stage_lengths k
    simp only [relocateState,lenP,lenN,lenZ,lenM,lenAll,pcC]
    omega
  · simpa only [relocateState] using coeffC
  · simpa only [relocateState] using ptrC
  · simpa only [relocateState] using countC
  · simpa only [relocateState] using frontC
  · intro x hx
    change vc.memory x = initial.memory x
    obtain ⟨hxC,hxM,hxZ,hxN,hxP⟩ := arena_windows (initial.indices 1600) (initial.indices 1601) W P stride x hx
    exact (memC x hxC).trans ((memM x hxM).trans ((memZ x hxZ).trans ((memN x hxN).trans (memP x hxP))))
  · intro i hi hScratch h22 h23 h1
    change vc.indices i = initial.indices i
    exact (metaC i hi (by omega) h22 h23 h1).trans
      ((metaMP i hi).trans (allocation_frame k initial i hi hScratch))
  · intro i hi
    change vc.registers i = initial.registers i
    exact (regC i (by omega)).trans ((regM i hi).trans ((regZ i (by omega)).trans ((regN i hi).trans (regP i (by omega)))))
  · exact composed_clock_bound W P (NLAToomRootExecution.rootClock k W) tp tz tm tc costP costZ costM costC

theorem matrixProgram_in_caller (before after : Program) (stop : Instruction) (k : ℕ) (hk : 2 ≤ k)
    (a b c d q : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hPositive : 0 < initial.indices 1500) (hCount : initial.indices 1609 ≤ initial.indices 1500)
    (hDegrees : ∀ r < 5, (inputPolynomial a b c d q r).degree < (inputCount initial r : WithBot ℕ))
    (hBefore : ∀ r < 5, inputSource initial r+2*inputCount initial r ≤ initial.indices 1600+initial.indices 1601)
    (hWords : ∀ r < 5, ∀ i < inputCount initial r,
      readComplex initial.memory (inputSource initial r) i = (inputPolynomial a b c d q r).coeff i) :
    let P := initial.indices 1500
    let W := P+initial.indices 1525
    let pad := initial.indices 1600+initial.indices 1601+2
    let out := pad+14*W
    let stride := (4+67*k)*W
    let target := out+8*stride
    let frontier := initial.indices 1601+2+14*W+8*stride+8*P
    ∃ ticks final, execute (embedProgram before (matrixProgram k) after stop) ticks initial = some final ∧
      (embedProgram before (matrixProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((matrixProgram k).length-1) ∧
      (∀ r < 4, ∀ i < P, readComplex final.memory (target+2*P*r) i = (outputPolynomial a b c d q r).coeff i) ∧
      final.indices 1522 = target-initial.indices 1600 ∧ final.indices 1523 = P ∧ final.indices 1601 = frontier ∧
      (∀ x, x < initial.indices 1600+initial.indices 1601 ∨ initial.indices 1600+frontier ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → (i < 1550 ∨ 1570 ≤ i) → i ≠ 1522 → i ≠ 1523 → i ≠ 1601 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k W+151*W+88*(2*W-1)+76*P+644 := by
  dsimp only
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := matrixProgram_correct k hk a b c d q
    {initial with pc := 0} rfl hPositive hCount hDegrees hBefore hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (matrixProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (matrixProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

theorem partial_output_support (cut : ℕ) (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (NLAPolynomialHalfGcdAlgebra.act (NLAPolynomialHalfGcdAlgebra.partialTransform cut f g) f g).2 ≠ 0)
    (r : ℕ) (hr : r < 4) :
    let R := NLAPolynomialHalfGcdAlgebra.partialTransform cut f g
    let q := (NLAPolynomialHalfGcdAlgebra.act R f g).1/(NLAPolynomialHalfGcdAlgebra.act R f g).2
    (outputPolynomial R.a R.b R.c R.d q r).degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) := by
  have h := NLAPolynomialEuclideanPrefixBound.step_prefix_support cut f g hOrder hD
  dsimp only at h ⊢
  interval_cases r
  · simpa [outputPolynomial,NLAPolynomialHalfGcdAlgebra.compose,NLAPolynomialHalfGcdAlgebra.step] using h.1
  · simpa [outputPolynomial,NLAPolynomialHalfGcdAlgebra.compose,NLAPolynomialHalfGcdAlgebra.step] using h.2.1
  · simpa [outputPolynomial,NLAPolynomialHalfGcdAlgebra.compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg] using h.2.2.1
  · simpa [outputPolynomial,NLAPolynomialHalfGcdAlgebra.compose,NLAPolynomialHalfGcdAlgebra.step,sub_eq_add_neg] using h.2.2.2

theorem partial_output_crop_exact (cut : ℕ) (f g : Polynomial ℂ) (hOrder : g.natDegree ≤ f.natDegree)
    (hD : (NLAPolynomialHalfGcdAlgebra.act (NLAPolynomialHalfGcdAlgebra.partialTransform cut f g) f g).2 ≠ 0)
    (r : ℕ) (hr : r < 4) :
    let R := NLAPolynomialHalfGcdAlgebra.partialTransform cut f g
    let q := (NLAPolynomialHalfGcdAlgebra.act R f g).1/(NLAPolynomialHalfGcdAlgebra.act R f g).2
    NLANewtonReciprocal.truncate (f.natDegree+1) (outputPolynomial R.a R.b R.c R.d q r) =
      outputPolynomial R.a R.b R.c R.d q r := by
  exact NLANewtonReciprocal.truncate_eq_self _ _ (partial_output_support cut f g hOrder hD r hr)

end NLAPolynomialEuclideanMatrix
end
