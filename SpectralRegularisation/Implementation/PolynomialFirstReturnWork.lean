module

public import SpectralRegularisation.Implementation.PolynomialTablePadMachineWork
public import SpectralRegularisation.Implementation.ToomMatrixApplyMachineWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual first-return prelude: restore the saved parent, materialize six
common-capacity inputs, then apply the child's computed transform to the
original pair. The recursive controller must instantiate the ordinary saved
frame and child-return data invariants; no child trace is an input here. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFirstReturn

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree

def sequence (p q : Program) : Program :=
  embedProgram [] p (q.map (relocateInstruction p.length .halt)) (.copy 0 0 p.length)

theorem sequence_length (p q : Program) : (sequence p q).length = p.length+q.length := by
  simp [sequence,embedProgram]

theorem sequence_as_right (p q : Program) : sequence p q =
    embedProgram (p.map (relocateInstruction 0 (.copy 0 0 p.length))) q [] .halt := by
  simp [sequence,embedProgram]

theorem sequence_execute (p q : Program) (tp tq : ℕ) (initial middle final : MachineState)
    (ep : execute p tp initial = some middle) (hp : Halted p middle)
    (eq : execute q tq {middle with pc := 0} = some final) (hq : Halted q final) :
    execute (sequence p q) (tp+1+tq) initial = some (relocateState p.length final) ∧
      Halted (sequence p q) (relocateState p.length final) := by
  have left := embedProgram_execute [] p (q.map (relocateInstruction p.length .halt))
    (.copy 0 0 p.length) tp initial middle ep
  have leftStop := embedProgram_halt_target [] p (q.map (relocateInstruction p.length .halt))
    (.copy 0 0 p.length) middle hp
  simp only [relocateState,List.length_nil,Nat.zero_add] at left leftStop
  have jump := NLAPolynomialRecursionFrameMachine.jump_execute (sequence p q) middle p.length leftStop
  have prefixLength : (p.map (relocateInstruction 0 (.copy 0 0 p.length))).length = p.length := by simp
  have start : relocateState (p.map (relocateInstruction 0 (.copy 0 0 p.length))).length
      {middle with pc := 0} = {middle with pc := p.length} := by simp [relocateState]
  have right := embedProgram_execute (p.map (relocateInstruction 0 (.copy 0 0 p.length))) q [] .halt
    tq {middle with pc := 0} final eq
  rw [start,←sequence_as_right] at right
  have rightStop := embedProgram_halt_target (p.map (relocateInstruction 0 (.copy 0 0 p.length))) q [] .halt final hq
  rw [←sequence_as_right] at rightStop
  simp only [prefixLength] at right rightStop
  have first := NLAScalarTrialSelector.execute_trans _ tp 1 initial middle _ left jump
  exact ⟨NLAScalarTrialSelector.execute_trans _ (tp+1) tq initial _ _ first right,rightStop⟩

def padAssignments : List Assignment := [
  .literal 1606 0,.literal 1607 2,.add 1420 1500 1606,.add 1421 1600 1601,
  .add 1400 1600 1608,.add 1401 1609 1606,.mul 1426 1609 1607,
  .add 1402 1400 1426,.add 1403 1609 1606,.add 1404 1402 1426,.add 1405 1609 1606,
  .add 1406 1404 1426,.add 1407 1609 1606,
  .add 1408 1600 1502,.add 1409 1500 1606,.add 1410 1600 1503,.add 1411 1501 1606,
  .literal 1427 12,.mul 1427 1420 1427,.add 1622 1601 1427,.mul 1426 1420 1607]

def matrixAssignments (k : ℕ) : List Assignment := [
  .literal 1606 0,.add 1150 1420 1606,.add 1151 1421 1606,
  .add 1152 1151 1426,.add 1153 1152 1426,.add 1154 1153 1426,
  .add 1155 1154 1426,.add 1156 1155 1426,.add 1157 1600 1622,
  .literal 1623 (4+67*k),.mul 1623 1623 1420,
  .literal 1624 4,.mul 1624 1624 1623,.add 1624 1622 1624]

def finishAssignments : List Assignment := [
  .literal 1606 0,.add 1601 1624 1606,.add 1517 1622 1606,.sub 1518 1105 1600,
  .literal 1519 2,.mul 1519 1519 1500,.literal 1520 1,.sub 1519 1519 1520]

def appliedProgram (k : ℕ) : Program :=
  sequence (program (matrixAssignments k))
    (sequence (NLAToomMatrixApplyMachine.matrixProgram k) (program finishAssignments))

def paddedProgram (k : ℕ) : Program :=
  sequence (program padAssignments) (sequence (NLAPolynomialTablePadMachine.tablesProgram 6) (appliedProgram k))

def returnProgram (k : ℕ) : Program :=
  sequence (NLAPolynomialRecursionFrameMachine.popProgram 31) (paddedProgram k)

def tableSource (s : MachineState) : ℕ → ℕ
  | 0 => s.indices 1600+s.indices 1608
  | 1 => s.indices 1600+s.indices 1608+2*s.indices 1609
  | 2 => s.indices 1600+s.indices 1608+4*s.indices 1609
  | 3 => s.indices 1600+s.indices 1608+6*s.indices 1609
  | 4 => s.indices 1600+s.indices 1502
  | _ => s.indices 1600+s.indices 1503

def tableCount (s : MachineState) (r : ℕ) : ℕ :=
  if r < 4 then s.indices 1609 else if r = 4 then s.indices 1500 else s.indices 1501

theorem padAssignments_values (s : MachineState) :
    (run padAssignments s).indices 1420 = s.indices 1500 ∧
    (run padAssignments s).indices 1421 = s.indices 1600+s.indices 1601 ∧
    (∀ r < 6, (run padAssignments s).indices (1400+2*r) = tableSource s r) ∧
    (∀ r < 6, (run padAssignments s).indices (1401+2*r) = tableCount s r) ∧
    (run padAssignments s).indices 1622 = s.indices 1601+12*s.indices 1500 ∧
    (run padAssignments s).indices 1426 = 2*s.indices 1500 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [run,applyAssignment,value,destination,padAssignments]
  · simp [run,applyAssignment,value,destination,padAssignments]
  · intro r hr
    interval_cases r <;> simp [run,applyAssignment,value,destination,padAssignments,tableSource] <;> omega
  · intro r hr
    interval_cases r <;> simp [run,applyAssignment,value,destination,padAssignments,tableCount]
  · simp [run,applyAssignment,value,destination,padAssignments]
    omega
  · simp [run,applyAssignment,value,destination,padAssignments]
    omega

theorem padAssignments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i)
    (h6 : i ≠ 1606) (h7 : i ≠ 1607) (h22 : i ≠ 1622) :
    (run padAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [padAssignments,destination]
  omega

theorem matrixAssignments_values (k : ℕ) (s : MachineState) :
    (run (matrixAssignments k) s).indices 1150 = s.indices 1420 ∧
    (∀ r < 6, (run (matrixAssignments k) s).indices (1151+r) = s.indices 1421+r*s.indices 1426) ∧
    (run (matrixAssignments k) s).indices 1157 = s.indices 1600+s.indices 1622 ∧
    (run (matrixAssignments k) s).indices 1623 = (4+67*k)*s.indices 1420 ∧
    (run (matrixAssignments k) s).indices 1624 = s.indices 1622+4*((4+67*k)*s.indices 1420) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [run,applyAssignment,value,destination,matrixAssignments]
  · intro r hr
    interval_cases r <;> simp [run,applyAssignment,value,destination,matrixAssignments] <;> omega
  · simp [run,applyAssignment,value,destination,matrixAssignments]
  · simp [run,applyAssignment,value,destination,matrixAssignments]
  · simp [run,applyAssignment,value,destination,matrixAssignments]

theorem matrixAssignments_frame (k : ℕ) (s : MachineState) (i : ℕ) (hi : 1160 ≤ i)
    (h6 : i ≠ 1606) (h23 : i ≠ 1623) (h24 : i ≠ 1624) :
    (run (matrixAssignments k) s).indices i = s.indices i := by
  apply run_index_outside
  simp [matrixAssignments,destination]
  omega

theorem finishAssignments_values (s : MachineState) :
    (run finishAssignments s).indices 1601 = s.indices 1624 ∧
    (run finishAssignments s).indices 1517 = s.indices 1622 ∧
    (run finishAssignments s).indices 1518 = s.indices 1105-s.indices 1600 ∧
    (run finishAssignments s).indices 1519 = 2*s.indices 1500-1 := by
  simp [run,applyAssignment,value,destination,finishAssignments]

theorem finishAssignments_frame (s : MachineState) (i : ℕ) (_hi : 1160 ≤ i)
    (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h17 : i ≠ 1517) (h18 : i ≠ 1518)
    (h19 : i ≠ 1519) (h20 : i ≠ 1520) : (run finishAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [finishAssignments,destination]
  omega

def inputPolynomial (a b c d f g : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f | _ => g

theorem appliedProgram_correct (k P arena padBase outRel : ℕ) (hk : 2 ≤ k) (hPositive : 0 < P)
    (a b c d f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hc : c.degree < (P : WithBot ℕ)) (hd : d.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1420 = P) (hParent : initial.indices 1500 = P)
    (hBase : initial.indices 1421 = padBase) (hTwo : initial.indices 1426 = 2*P)
    (hArena : initial.indices 1600 = arena) (hOut : initial.indices 1622 = outRel)
    (hEnd : arena+outRel = padBase+12*P)
    (hWords : ∀ r < 6, ∀ i < P, readComplex initial.memory (padBase+2*P*r) i =
      (inputPolynomial a b c d f g r).coeff i) :
    let stride := (4+67*k)*P
    ∃ ticks final, execute (appliedProgram k) ticks initial = some final ∧ Halted (appliedProgram k) final ∧
      final.pc = (NLAToomMatrixApplyMachine.matrixProgram k).length+23 ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel) i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ x, x < arena+outRel ∨ arena+outRel+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1160 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1517 → i ≠ 1518 → i ≠ 1519 → i ≠ 1520 →
        i ≠ 1623 → i ≠ 1624 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+103 := by
  dsimp only
  let stride := (4+67*k)*P
  let ready := run (matrixAssignments k) initial
  obtain ⟨countM,ptrM,outM,strideM,frontM⟩ := matrixAssignments_values k initial
  have countReady : ready.indices 1150 = P := countM.trans hP
  have ptrReady (r : ℕ) (hr : r < 6) : ready.indices (1151+r) = padBase+2*P*r := by
    simpa [ready,hBase,hTwo,Nat.mul_comm] using ptrM r hr
  have outReady : ready.indices 1157 = arena+outRel := by simpa [ready,hArena,hOut] using outM
  have wordsAt (r : ℕ) (hr : r < 6) (i : ℕ) (hi : i < P) :
      readComplex ready.memory (padBase+2*P*r) i = (inputPolynomial a b c d f g r).coeff i :=
    hWords r hr i hi
  have before (r : ℕ) (hr : r < 6) : padBase+2*P*r+2*P ≤ arena+outRel := by
    rw [hEnd]
    nlinarith
  obtain ⟨tm,v,em,sm,pcM,strideV,secondV,coeffC,coeffD,memM,ixM,regM,costM⟩ :=
    NLAToomMatrixApplyMachine.matrixProgram_correct k hk P
      padBase (padBase+2*P) (padBase+4*P) (padBase+6*P) (padBase+8*P) (padBase+10*P) (arena+outRel)
      hPositive (by simpa using before 0 (by decide)) (by simpa using before 1 (by decide))
      (by nlinarith [before 2 (by decide)]) (by nlinarith [before 3 (by decide)])
      (by nlinarith [before 4 (by decide)]) (by nlinarith [before 5 (by decide)])
      a b c d f g ha hb hc hd hf hg {ready with pc := 0} rfl countReady
      (by simpa using ptrReady 0 (by decide)) (by simpa using ptrReady 1 (by decide))
      (by convert ptrReady 2 (by decide) using 1;ring) (by convert ptrReady 3 (by decide) using 1;ring)
      (by convert ptrReady 4 (by decide) using 1;ring) (by convert ptrReady 5 (by decide) using 1;ring) outReady
      (by simpa [inputPolynomial] using wordsAt 0 (by decide))
      (by simpa [inputPolynomial] using wordsAt 1 (by decide))
      (by simpa [inputPolynomial,show 2*P*2 = 4*P by ring] using wordsAt 2 (by decide))
      (by simpa [inputPolynomial,show 2*P*3 = 6*P by ring] using wordsAt 3 (by decide))
      (by simpa [inputPolynomial,show 2*P*4 = 8*P by ring] using wordsAt 4 (by decide))
      (by simpa [inputPolynomial,show 2*P*5 = 10*P by ring] using wordsAt 5 (by decide))
  have ixV (i : ℕ) (hi : 1160 ≤ i) : v.indices i = ready.indices i :=
    ixM i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ixOld (i : ℕ) (hi : 1160 ≤ i) (h6 : i ≠ 1606) (h23 : i ≠ 1623) (h24 : i ≠ 1624) :
      v.indices i = initial.indices i := (ixV i hi).trans (matrixAssignments_frame k initial i hi h6 h23 h24)
  have arenaV : v.indices 1600 = arena := (ixOld 1600 (by decide) (by decide) (by decide) (by decide)).trans hArena
  have outV : v.indices 1622 = outRel := (ixOld 1622 (by decide) (by decide) (by decide) (by decide)).trans hOut
  have parentV : v.indices 1500 = P := (ixOld 1500 (by decide) (by decide) (by decide) (by decide)).trans hParent
  have frontV : v.indices 1624 = outRel+4*stride := by
    rw [ixV 1624 (by decide)]
    simpa [ready,hP,hOut,stride] using frontM
  obtain ⟨ef,sf,pcF⟩ := program_correct finishAssignments {v with pc := 0} rfl
  have inner := sequence_execute (NLAToomMatrixApplyMachine.matrixProgram k) (program finishAssignments)
    tm 8 {ready with pc := 0} v (run finishAssignments {v with pc := 0}) em sm ef sf
  obtain ⟨ea,sa,pcA⟩ := program_correct (matrixAssignments k) initial hpc
  have whole := sequence_execute (program (matrixAssignments k))
    (sequence (NLAToomMatrixApplyMachine.matrixProgram k) (program finishAssignments))
    14 (tm+1+8) initial ready (relocateState (NLAToomMatrixApplyMachine.matrixProgram k).length
      (run finishAssignments {v with pc := 0})) ea sa inner.1 inner.2
  obtain ⟨frontF,cF,dF,countF⟩ := finishAssignments_values {v with pc := 0}
  refine ⟨14+1+(tm+1+8),_,whole.1,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp only [relocateState]
    rw [pcF]
    simp [program_length,matrixAssignments,finishAssignments]
    omega
  · exact frontF.trans frontV
  · exact cF.trans outV
  · change (run finishAssignments {v with pc := 0}).indices 1518 = outRel+2*stride
    rw [dF]
    change v.indices 1105-v.indices 1600 = outRel+2*stride
    rw [secondV,arenaV]
    omega
  · simpa [relocateState,parentV] using countF
  · simpa [relocateState,run_memory] using coeffC
  · simpa [relocateState,run_memory] using coeffD
  · simpa [relocateState,run_memory,ready] using memM
  · intro i hi h1 h6 h17 h18 h19 h20 h23 h24
    exact (finishAssignments_frame {v with pc := 0} i hi h1 h6 h17 h18 h19 h20).trans
      (ixOld i hi h6 h23 h24)
  · intro i hi
    change (run finishAssignments {v with pc := 0}).registers i = initial.registers i
    rw [run_reals]
    exact regM i hi

theorem paddedProgram_correct (k P arena frontier : ℕ) (hk : 2 ≤ k) (hPositive : 0 < P)
    (a b c d f g : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc = 0)
    (hParent : initial.indices 1500 = P) (hArena : initial.indices 1600 = arena)
    (hFrontier : initial.indices 1601 = frontier)
    (hCounts : ∀ r < 6, tableCount initial r ≤ P)
    (hDegrees : ∀ r < 6, (inputPolynomial a b c d f g r).degree < (tableCount initial r : WithBot ℕ))
    (hBefore : ∀ r < 6, tableSource initial r+2*tableCount initial r ≤ arena+frontier)
    (hWords : ∀ r < 6, ∀ i < tableCount initial r,
      readComplex initial.memory (tableSource initial r) i = (inputPolynomial a b c d f g r).coeff i) :
    let stride := (4+67*k)*P
    let outRel := frontier+12*P
    ∃ ticks final, execute (paddedProgram k) ticks initial = some final ∧ Halted (paddedProgram k) final ∧
      final.pc = (NLAToomMatrixApplyMachine.matrixProgram k).length+329 ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel) i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ x, x < arena+frontier ∨ arena+outRel+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1607 → i ≠ 1517 → i ≠ 1518 → i ≠ 1519 → i ≠ 1520 →
        i ≠ 1622 → i ≠ 1623 → i ≠ 1624 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+114*P+331 := by
  dsimp only
  let stride := (4+67*k)*P
  let outRel := frontier+12*P
  let ready := run padAssignments initial
  obtain ⟨pReady,baseReady,sourcesReady,countsReady,outReady,twoReady⟩ := padAssignments_values initial
  have capReady : ready.indices 1420 = P := pReady.trans hParent
  have padBaseReady : ready.indices 1421 = arena+frontier := by
    simpa [ready,hArena,hFrontier] using baseReady
  obtain ⟨tp,v,ep,sp,pcP,coeffP,memP,ixP,regP,costP⟩ :=
    NLAPolynomialTablePadMachine.tablesProgram_correct 6 P (arena+frontier) (inputPolynomial a b c d f g)
      {ready with pc := 0} rfl (by decide) capReady padBaseReady
      (by intro r hr;rw [countsReady r hr];exact hCounts r hr)
      (by intro r hr;rw [countsReady r hr];exact hDegrees r hr)
      (by intro r hr;rw [sourcesReady r hr,countsReady r hr];exact hBefore r hr)
      (by intro r hr i hi;rw [countsReady r hr] at hi;rw [sourcesReady r hr];exact hWords r hr i hi)
  have sourceFrame (i : ℕ) (hi : 1500 ≤ i) (h6 : i ≠ 1606) (h7 : i ≠ 1607) (h22 : i ≠ 1622) :
      v.indices i = initial.indices i :=
    (ixP i (by omega) (by omega) (by omega)).trans (padAssignments_frame initial i hi h6 h7 h22)
  have pV : v.indices 1420 = P := (ixP 1420 (by decide) (by decide) (by decide)).trans capReady
  have parentV : v.indices 1500 = P := (sourceFrame 1500 (by decide) (by decide) (by decide) (by decide)).trans hParent
  have baseV : v.indices 1421 = arena+frontier := (ixP 1421 (by decide) (by decide) (by decide)).trans padBaseReady
  have twoV : v.indices 1426 = 2*P := by
    rw [ixP 1426 (by decide) (by decide) (by decide)]
    simpa [ready,hParent] using twoReady
  have arenaV : v.indices 1600 = arena := (sourceFrame 1600 (by decide) (by decide) (by decide) (by decide)).trans hArena
  have outV : v.indices 1622 = outRel := by
    rw [ixP 1622 (by decide) (by decide) (by decide)]
    simpa [ready,hParent,hFrontier,outRel] using outReady
  have degreeP (r : ℕ) (hr : r < 6) : (inputPolynomial a b c d f g r).degree < (P : WithBot ℕ) :=
    lt_of_lt_of_le (hDegrees r hr) (WithBot.coe_le_coe.mpr (hCounts r hr))
  obtain ⟨ta,u,ea,sa,pcA,frontA,cA,dA,capA,coeffC,coeffD,memA,ixA,regA,costA⟩ :=
    appliedProgram_correct k P arena (arena+frontier) outRel hk hPositive a b c d f g
      (by simpa [inputPolynomial] using degreeP 0 (by decide))
      (by simpa [inputPolynomial] using degreeP 1 (by decide))
      (by simpa [inputPolynomial] using degreeP 2 (by decide))
      (by simpa [inputPolynomial] using degreeP 3 (by decide))
      (by simpa [inputPolynomial] using degreeP 4 (by decide))
      (by simpa [inputPolynomial] using degreeP 5 (by decide))
      {v with pc := 0} rfl pV parentV baseV twoV arenaV outV (by dsimp [outRel];omega) coeffP
  have inner := sequence_execute (NLAPolynomialTablePadMachine.tablesProgram 6) (appliedProgram k)
    tp ta {ready with pc := 0} v u ep sp ea sa
  obtain ⟨es,ss,pcS⟩ := program_correct padAssignments initial hpc
  have whole := sequence_execute (program padAssignments)
    (sequence (NLAPolynomialTablePadMachine.tablesProgram 6) (appliedProgram k))
    21 (tp+1+ta) initial ready (relocateState (NLAPolynomialTablePadMachine.tablesProgram 6).length u)
    es ss inner.1 inner.2
  refine ⟨21+1+(tp+1+ta),_,whole.1,whole.2,?_,frontA,cA,dA,capA,?_,?_,?_,?_,?_,by nlinarith⟩
  · simp only [relocateState]
    rw [pcA]
    simp [program_length,padAssignments,NLAPolynomialTablePadMachine.tablesProgram_length]
    omega
  · simpa [relocateState] using coeffC
  · simpa [relocateState] using coeffD
  · intro x hx
    have outsideA : x < arena+outRel ∨ arena+outRel+4*stride ≤ x := by
      dsimp [outRel] at *
      omega
    have outsideP : x < arena+frontier ∨ arena+frontier+2*P*6 ≤ x := by
      dsimp [outRel] at *
      omega
    exact (memA x outsideA).trans (memP x outsideP)
  · intro i hi h1 h6 h7 h17 h18 h19 h20 h22 h23 h24
    exact (ixA i (by omega) h1 h6 h17 h18 h19 h20 h23 h24).trans (sourceFrame i hi h6 h7 h22)
  · intro i hi
    exact (regA i hi).trans (regP i (by omega))

def parentSource (s : MachineState) (values : List ℕ) : ℕ → ℕ
  | 0 => s.indices 1600+s.indices 1608
  | 1 => s.indices 1600+s.indices 1608+2*s.indices 1609
  | 2 => s.indices 1600+s.indices 1608+4*s.indices 1609
  | 3 => s.indices 1600+s.indices 1608+6*s.indices 1609
  | 4 => s.indices 1600+values.getD 2 0
  | _ => s.indices 1600+values.getD 3 0

def parentCount (s : MachineState) (values : List ℕ) (r : ℕ) : ℕ :=
  if r < 4 then s.indices 1609 else if r = 4 then values.getD 0 0 else values.getD 1 0

theorem returnProgram_correct (k P arena frontier B : ℕ) (hk : 2 ≤ k) (hPositive : 0 < P)
    (values : List ℕ) (scalars : ℕ → ℝ) (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B)
    (hParent : values.getD 0 0 = P) (a b c d f g : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hCursor : 39 ≤ initial.indices 1590)
    (hNaturals : ∀ i < 31, initial.memory (initial.indices 1605+(initial.indices 1590-39)+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, initial.memory (initial.indices 1605+initial.indices 1590-8+i) = scalars i)
    (hArena : initial.indices 1600 = arena) (hFrontier : initial.indices 1601 = frontier)
    (hCounts : ∀ r < 6, parentCount initial values r ≤ P)
    (hDegrees : ∀ r < 6, (inputPolynomial a b c d f g r).degree < (parentCount initial values r : WithBot ℕ))
    (hBefore : ∀ r < 6, parentSource initial values r+2*parentCount initial values r ≤ arena+frontier)
    (hWords : ∀ r < 6, ∀ i < parentCount initial values r,
      readComplex initial.memory (parentSource initial values r) i = (inputPolynomial a b c d f g r).coeff i) :
    let stride := (4+67*k)*P
    let outRel := frontier+12*P
    ∃ ticks final, execute (returnProgram k) ticks initial = some final ∧ Halted (returnProgram k) final ∧
      final.pc = (NLAToomMatrixApplyMachine.matrixProgram k).length+1049 ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧
      final.indices 1590 = initial.indices 1590-39 ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel) i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ i < 31, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → final.indices (1500+i) = values.getD i 0) ∧
      (∀ i < 8, final.registers (32+i) = scalars i) ∧
      (∀ x, x < arena+frontier ∨ arena+outRel+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1607 → i ≠ 1622 → i ≠ 1623 → i ≠ 1624 →
        final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+772 := by
  dsimp only
  obtain ⟨tp,v,ep,sp,pcP,cursorP,memP,valuesP,realsP,ixP,regP,costP⟩ :=
    NLAPolynomialRecursionFrameMachine.popProgram_correct 31 B (by decide) values scalars hLength hBound
      initial hpc hCursor hNaturals hScalars
  have arenaV : v.indices 1600 = arena := (ixP 1600 (by decide)).trans hArena
  have frontierV : v.indices 1601 = frontier := (ixP 1601 (by decide)).trans hFrontier
  have parentV : v.indices 1500 = P := by simpa using (valuesP 0 (by decide)).trans hParent
  have sourceV (r : ℕ) (hr : r < 6) : tableSource {v with pc := 0} r = parentSource initial values r := by
    have root := ixP 1600 (by decide)
    have base := ixP 1608 (by decide)
    have count := ixP 1609 (by decide)
    have fptr := valuesP 2 (by decide)
    have gptr := valuesP 3 (by decide)
    interval_cases r <;> simp [tableSource,parentSource,root,base,count,fptr,gptr]
  have countV (r : ℕ) (hr : r < 6) : tableCount {v with pc := 0} r = parentCount initial values r := by
    have count := ixP 1609 (by decide)
    have fn := valuesP 0 (by decide)
    have gn := valuesP 1 (by decide)
    interval_cases r <;> simp [tableCount,parentCount,count,fn,gn]
  obtain ⟨ta,u,ea,sa,pcA,frontA,cA,dA,capA,coeffC,coeffD,memA,ixA,regA,costA⟩ :=
    paddedProgram_correct k P arena frontier hk hPositive a b c d f g {v with pc := 0} rfl
      parentV arenaV frontierV
      (by intro r hr;rw [countV r hr];exact hCounts r hr)
      (by intro r hr;rw [countV r hr];exact hDegrees r hr)
      (by intro r hr;rw [sourceV r hr,countV r hr];exact hBefore r hr)
      (by intro r hr i hi;rw [countV r hr] at hi;rw [sourceV r hr,memP];exact hWords r hr i hi)
  have whole := sequence_execute (NLAPolynomialRecursionFrameMachine.popProgram 31) (paddedProgram k)
    tp ta initial v u ep sp ea sa
  refine ⟨tp+1+ta,_,whole.1,whole.2,?_,frontA,cA,dA,capA,?_,?_,?_,?_,?_,?_,?_,?_,by nlinarith⟩
  · simp [relocateState,NLAPolynomialRecursionFrameMachine.popProgram_length,pcA]
    omega
  · exact (ixA 1590 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cursorP
  · simpa [relocateState] using coeffC
  · simpa [relocateState] using coeffD
  · intro i hi h17 h18 h19 h20
    exact (ixA (1500+i) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (valuesP i hi)
  · intro i hi
    exact (regA (32+i) (by omega)).trans (realsP i hi)
  · intro x hx
    exact (memA x hx).trans (congrFun memP x)
  · intro i hi h1 h6 h7 h22 h23 h24
    exact (ixA i (by omega) h1 h6 h7 (by omega) (by omega) (by omega) (by omega) h22 h23 h24).trans (ixP i hi)
  · intro i hi
    exact (regA i (by omega)).trans (regP i (by omega) (Or.inr hi))

theorem returnProgram_in_caller (before after : Program) (stop : Instruction) (k P arena frontier B : ℕ) (hk : 2 ≤ k) (hPositive : 0 < P)
    (values : List ℕ) (scalars : ℕ → ℝ) (hLength : values.length = 31) (hBound : ∀ q ∈ values, q ≤ B)
    (hParent : values.getD 0 0 = P) (a b c d f g : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCursor : 39 ≤ initial.indices 1590)
    (hNaturals : ∀ i < 31, initial.memory (initial.indices 1605+(initial.indices 1590-39)+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, initial.memory (initial.indices 1605+initial.indices 1590-8+i) = scalars i)
    (hArena : initial.indices 1600 = arena) (hFrontier : initial.indices 1601 = frontier)
    (hCounts : ∀ r < 6, parentCount initial values r ≤ P)
    (hDegrees : ∀ r < 6, (inputPolynomial a b c d f g r).degree < (parentCount initial values r : WithBot ℕ))
    (hBefore : ∀ r < 6, parentSource initial values r+2*parentCount initial values r ≤ arena+frontier)
    (hWords : ∀ r < 6, ∀ i < parentCount initial values r,
      readComplex initial.memory (parentSource initial values r) i = (inputPolynomial a b c d f g r).coeff i) :
    let stride := (4+67*k)*P
    let outRel := frontier+12*P
    ∃ ticks final, execute (embedProgram before (returnProgram k) after stop) ticks initial = some final ∧
      (embedProgram before (returnProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((NLAToomMatrixApplyMachine.matrixProgram k).length+1049) ∧
      final.indices 1601 = outRel+4*stride ∧ final.indices 1517 = outRel ∧
      final.indices 1518 = outRel+2*stride ∧ final.indices 1519 = 2*P-1 ∧
      final.indices 1590 = initial.indices 1590-39 ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel) i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (arena+outRel+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ i < 31, i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → final.indices (1500+i) = values.getD i 0) ∧
      (∀ i < 8, final.registers (32+i) = scalars i) ∧
      (∀ x, x < arena+frontier ∨ arena+outRel+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1607 → i ≠ 1622 → i ≠ 1623 → i ≠ 1624 →
        final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+114*P+341*Nat.clog 2 (B+1)+772 := by
  dsimp only
  have h := returnProgram_correct k P arena frontier B hk hPositive values scalars hLength hBound hParent
    a b c d f g {initial with pc := 0} rfl hCursor hNaturals hScalars hArena hFrontier hCounts hDegrees hBefore hWords
  dsimp only at h
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := h
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (returnProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (returnProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

theorem returnProgram_length (k : ℕ) : (returnProgram k).length =
    1050+(NLAToomMatrixApplyMachine.matrixProgram k).length := by
  simp [returnProgram,paddedProgram,appliedProgram,sequence_length,program_length,
    padAssignments,matrixAssignments,finishAssignments,
    NLAPolynomialRecursionFrameMachine.popProgram_length,NLAPolynomialTablePadMachine.tablesProgram_length]
  omega

end NLAPolynomialFirstReturn
end
