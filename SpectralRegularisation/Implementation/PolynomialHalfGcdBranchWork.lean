module

public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork
public import SpectralRegularisation.Implementation.PolynomialResultantInputScanWork

@[expose] public section

/-! Actual post-return degree scan and half-GCD branch flag. The program
reads the computed C/D coefficient arrays, distinguishes a zero second
polynomial from degree zero, and compares the actual degree with the cut. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdBranch

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def scanAssignments : List Assignment := [
  .literal 1540 0,.add 1140 1519 1540,.add 1141 1519 1540,
  .add 1142 1600 1517,.add 1143 1600 1518]

def decisionProgram : Program := [
  .indexLiteral 1541 1 1,.indexAdd 1511 1130 1540 2,.indexAdd 1512 1131 1540 3,
  .indexAdd 1513 1130 1541 4,.indexAdd 1514 16 1540 5,
  .indexBranchLT 1540 1514 6 8,.indexBranchLT 1512 1515 8 7,
  .indexLiteral 1521 1 9,.indexLiteral 1521 0 9,.halt]

def decisionReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1541 1
  let ix := Function.update ix 1511 (s.indices 1130)
  let ix := Function.update ix 1512 (s.indices 1131)
  let ix := Function.update ix 1513 (s.indices 1130+1)
  {s with pc := 5,indices := Function.update ix 1514 (s.indices 16)}

def decisionValue (s : MachineState) : ℕ :=
  if s.indices 16 = 0 ∨ s.indices 1131 < s.indices 1515 then 0 else 1

def decisionResult (s : MachineState) : MachineState :=
  {decisionReady s with pc := 9,indices := Function.update (decisionReady s).indices 1521 (decisionValue s)}

def leadingProgram : Program := [
  .copy 36 20 1,.copy 37 21 2,.copy 38 22 3,.copy 39 23 4,.halt]

def leadingResult (s : MachineState) : MachineState :=
  let re := Function.update s.registers 36 (s.registers 20)
  let re := Function.update re 37 (s.registers 21)
  let re := Function.update re 38 (s.registers 22)
  {s with pc := 4,registers := Function.update re 39 (s.registers 23)}

def branchProgram : Program := sequence (program scanAssignments)
  (sequence (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence decisionProgram leadingProgram))

theorem branchProgram_length : branchProgram.length = 79 := by
  simp [branchProgram,NLAPolynomialFirstReturn.sequence_length,program_length,scanAssignments,
    NLAPolynomialResultantInputScan.prefixProgram_length,decisionProgram,leadingProgram]

theorem scanAssignments_values (s : MachineState) :
    (run scanAssignments s).indices 1140 = s.indices 1519 ∧
    (run scanAssignments s).indices 1141 = s.indices 1519 ∧
    (run scanAssignments s).indices 1142 = s.indices 1600+s.indices 1517 ∧
    (run scanAssignments s).indices 1143 = s.indices 1600+s.indices 1518 ∧
    (run scanAssignments s).indices 1540 = 0 := by
  simp [run,applyAssignment,value,destination,scanAssignments]

theorem scanAssignments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (hne : i ≠ 1540) :
    (run scanAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simp [scanAssignments,destination]
  omega

theorem decisionReady_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1540 = 0) :
    execute decisionProgram 5 s = some (decisionReady s) := by
  simp [execute,step,decisionProgram,decisionReady,hpc,hZero]

theorem decisionProgram_correct (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1540 = 0) :
    ∃ ticks, execute decisionProgram ticks s = some (decisionResult s) ∧
      Halted decisionProgram (decisionResult s) ∧ ticks ≤ 8 := by
  by_cases hEmpty : s.indices 16 = 0
  · refine ⟨7,?_,rfl,by omega⟩
    simp [execute,step,decisionProgram,decisionResult,decisionReady,decisionValue,hpc,hZero,hEmpty]
  · have hPos : 0 < s.indices 16 := Nat.pos_of_ne_zero hEmpty
    by_cases hSmall : s.indices 1131 < s.indices 1515
    · refine ⟨8,?_,rfl,by omega⟩
      simp [execute,step,decisionProgram,decisionResult,decisionReady,decisionValue,hpc,hZero,hEmpty,hPos,hSmall]
    · refine ⟨8,?_,rfl,by omega⟩
      simp [execute,step,decisionProgram,decisionResult,decisionReady,decisionValue,hpc,hZero,hEmpty,hPos,hSmall]

theorem decisionResult_frame (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (h11 : i ≠ 1511) (h12 : i ≠ 1512) (h13 : i ≠ 1513) (h14 : i ≠ 1514)
    (h21 : i ≠ 1521) (h41 : i ≠ 1541) : (decisionResult s).indices i = s.indices i := by
  simp [decisionResult,decisionReady,Function.update_of_ne h11,Function.update_of_ne h12,
    Function.update_of_ne h13,Function.update_of_ne h14,Function.update_of_ne h21,Function.update_of_ne h41]

theorem leadingProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute leadingProgram 4 s = some (leadingResult s) ∧ Halted leadingProgram (leadingResult s) := by
  constructor
  · simp [execute,step,leadingProgram,leadingResult,hpc]
  · rfl

theorem leadingResult_values (s : MachineState) :
    word (leadingResult s) 36 37 = word s 20 21 ∧ word (leadingResult s) 38 39 = word s 22 23 := by
  simp [word,leadingResult]

theorem leadingResult_frame (s : MachineState) (i : ℕ) (h36 : i ≠ 36) (h37 : i ≠ 37)
    (h38 : i ≠ 38) (h39 : i ≠ 39) : (leadingResult s).registers i = s.registers i := by
  simp [leadingResult,Function.update_of_ne h36,Function.update_of_ne h37,Function.update_of_ne h38,Function.update_of_ne h39]

theorem branchProgram_correct (N arena cRel dRel cut : ℕ) (C D : Polynomial ℂ) (hC : C ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) (hDegreeD : D.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0) (hCount : initial.indices 1519 = N)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hCut : initial.indices 1515 = cut)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < N, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    ∃ ticks final, execute branchProgram ticks initial = some final ∧ Halted branchProgram final ∧ final.pc = 78 ∧
      final.indices 1511 = C.natDegree ∧ final.indices 1512 = D.natDegree ∧
      final.indices 1513 = C.natDegree+1 ∧ final.indices 1514 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 1513 ≤ N ∧ final.indices 1514 ≤ N ∧
      final.indices 1521 = (if D = 0 ∨ D.natDegree < cut then 0 else 1) ∧
      word final 20 21 = C.leadingCoeff ∧ word final 22 23 = D.leadingCoeff ∧
      word final 36 37 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1512 → i ≠ 1513 → i ≠ 1514 → i ≠ 1521 → i ≠ 1540 → i ≠ 1541 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → i ≠ 36 → i ≠ 37 → i ≠ 38 → i ≠ 39 → final.registers i = initial.registers i) ∧
      ticks ≤ 24*N+51 := by
  let ready := run scanAssignments initial
  obtain ⟨countC,countD,ptrC,ptrD,zeroS⟩ := scanAssignments_values initial
  obtain ⟨ts,v,es,ss,pcS,degreeC,degreeD,leadC,leadD,zeroFlag,trimD,memS,ixS,regS,costS⟩ :=
    NLAPolynomialResultantInputScan.scanProgram_correct N N (arena+cRel) (arena+dRel) C D hDegreeC hDegreeD
      {ready with pc := 0} rfl (countC.trans hCount) (countD.trans hCount)
      (by simpa [ready,hArena,hCRel] using ptrC) (by simpa [ready,hArena,hDRel] using ptrD) hCWords hDWords
  have zeroV : v.indices 1540 = 0 :=
    (ixS 1540 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zeroS
  have cutV : v.indices 1515 = cut := by
    rw [ixS 1515 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (scanAssignments_frame initial 1515 (by decide) (by decide)).trans hCut
  obtain ⟨td,ed,sd,costD⟩ := decisionProgram_correct {v with pc := 0} rfl zeroV
  obtain ⟨el,sl⟩ := leadingProgram_correct {decisionResult {v with pc := 0} with pc := 0} rfl
  have inner := sequence_execute decisionProgram leadingProgram td 4 {v with pc := 0}
    (decisionResult {v with pc := 0}) (leadingResult {decisionResult {v with pc := 0} with pc := 0}) ed sd el sl
  have middle := sequence_execute (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence decisionProgram leadingProgram)
    ts (td+1+4) {ready with pc := 0} v (relocateState decisionProgram.length
      (leadingResult {decisionResult {v with pc := 0} with pc := 0})) es ss inner.1 inner.2
  obtain ⟨er,sr,pcR⟩ := program_correct scanAssignments initial hpc
  have whole := sequence_execute (program scanAssignments)
    (sequence (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence decisionProgram leadingProgram))
    5 (ts+1+(td+1+4)) initial ready
    (relocateState (NLAPolynomialResultantInputScan.prefixProgram [.halt]).length
      (relocateState decisionProgram.length (leadingResult {decisionResult {v with pc := 0} with pc := 0})))
    er sr middle.1 middle.2
  have countBoundC : C.natDegree+1 ≤ N := by
    have hc' := hDegreeC
    rw [Polynomial.degree_eq_natDegree hC] at hc'
    have hlt : C.natDegree < N := by exact_mod_cast hc'
    omega
  have countBoundD : (if D = 0 then 0 else D.natDegree+1) ≤ N := by
    by_cases hD : D = 0
    · simp [hD]
    · have hd' := hDegreeD
      rw [Polynomial.degree_eq_natDegree hD] at hd'
      have hlt : D.natDegree < N := by exact_mod_cast hd'
      simp only [ite_eq_right hD]
      omega
  have flag : decisionValue {v with pc := 0} = (if D = 0 ∨ D.natDegree < cut then 0 else 1) := by
    by_cases hD : D = 0 <;> simp [decisionValue,trimD,degreeD,cutV,hD]
  refine ⟨5+1+(ts+1+(td+1+4)),_,whole.1,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,scanAssignments,NLAPolynomialResultantInputScan.prefixProgram_length,
      decisionProgram,leadingResult]
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeC
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeD
  · simp [relocateState,leadingResult,decisionResult,decisionReady,degreeC]
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using trimD
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,degreeC] using countBoundC
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,trimD] using countBoundD
  · simpa [relocateState,leadingResult,decisionResult] using flag
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadC
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadD
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadC
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadD
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,ready,run_memory] using memS
  · intro i hi h11 h12 h13 h14 h21 h40 h41
    change (decisionResult {v with pc := 0}).indices i = initial.indices i
    rw [decisionResult_frame _ i hi h11 h12 h13 h14 h21 h41]
    change v.indices i = initial.indices i
    rw [ixS i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact scanAssignments_frame initial i hi h40
  · intro i hi h36 h37 h38 h39
    change (leadingResult {decisionResult {v with pc := 0} with pc := 0}).registers i = initial.registers i
    rw [leadingResult_frame _ i h36 h37 h38 h39]
    exact regS i hi

theorem branchProgram_in_caller (before after : Program) (stop : Instruction)
    (N arena cRel dRel cut : ℕ) (C D : Polynomial ℂ) (hC : C ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) (hDegreeD : D.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length) (hCount : initial.indices 1519 = N)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hCut : initial.indices 1515 = cut)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < N, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    ∃ ticks final, execute (embedProgram before branchProgram after stop) ticks initial = some final ∧
      (embedProgram before branchProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+78 ∧
      final.indices 1511 = C.natDegree ∧ final.indices 1512 = D.natDegree ∧
      final.indices 1513 = C.natDegree+1 ∧ final.indices 1514 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 1513 ≤ N ∧ final.indices 1514 ≤ N ∧
      final.indices 1521 = (if D = 0 ∨ D.natDegree < cut then 0 else 1) ∧
      word final 20 21 = C.leadingCoeff ∧ word final 22 23 = D.leadingCoeff ∧
      word final 36 37 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1512 → i ≠ 1513 → i ≠ 1514 → i ≠ 1521 → i ≠ 1540 → i ≠ 1541 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → i ≠ 36 → i ≠ 37 → i ≠ 38 → i ≠ 39 → final.registers i = initial.registers i) ∧
      ticks ≤ 24*N+51 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := branchProgram_correct N arena cRel dRel cut C D hC
    hDegreeC hDegreeD {initial with pc := 0} rfl hCount hArena hCRel hDRel hCut hCWords hDWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before branchProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before branchProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialHalfGcdBranch
end
