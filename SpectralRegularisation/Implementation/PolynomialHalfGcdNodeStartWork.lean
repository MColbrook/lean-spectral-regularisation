module

public import SpectralRegularisation.Implementation.PolynomialResultantInputScanWork
public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork

@[expose] public section

/-! A uniform node-entry scan and initialization. Ordinary input capacities
may include leading zeros. Unused saved Nat fields are cleared before any
future frame push, so arbitrary old register contents are never decoded. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace NLAPolynomialHalfGcdNodeStart

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree Polynomial
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] run NLAPolynomialFirstReturn.sequence
  NLAPolynomialResultantInputScan.prefixProgram

def clearArguments : List Assignment := [
  .literal 1505 0,.literal 1506 0,.literal 1507 0,.literal 1508 0,.literal 1509 0,
  .literal 1510 0,.literal 1511 0,.literal 1512 0,.literal 1513 0,.literal 1514 0,
  .literal 1515 0,.literal 1516 0,.literal 1517 0,.literal 1518 0,.literal 1519 0,
  .literal 1520 0,.literal 1521 0,.literal 1522 0,.literal 1523 0,.literal 1524 0,
  .literal 1525 0,.literal 1526 0,.literal 1527 0,.literal 1528 0,.literal 1529 0,.literal 1530 0]

def scanArguments : List Assignment := [
  .literal 1550 0,.add 1140 1500 1550,.add 1141 1501 1550,
  .add 1142 1600 1502,.add 1143 1600 1503]++clearArguments

def finishArguments : List Assignment := [
  .literal 1551 1,.add 1500 1130 1551,.add 1501 16 1550,
  .add 1510 1130 1550,.add 1504 1601 1550]

def scalarProgram : Program := [
  .literal 32 1 1,.literal 33 0 2,.copy 34 20 3,.copy 35 21 4,
  .literal 36 0 5,.literal 37 0 6,.copy 38 22 7,.copy 39 23 8,.halt]

def scalarResult (s : MachineState) : MachineState :=
  let re := Function.update s.registers 32 1
  let re := Function.update re 33 0
  let re := Function.update re 34 (s.registers 20)
  let re := Function.update re 35 (s.registers 21)
  let re := Function.update re 36 0
  let re := Function.update re 37 0
  let re := Function.update re 38 (s.registers 22)
  {s with pc := 8,registers := Function.update re 39 (s.registers 23)}

def startProgram : Program := sequence (program scanArguments)
  (sequence (NLAPolynomialResultantInputScan.prefixProgram [.halt])
    (sequence (program finishArguments) scalarProgram))

theorem run_append (left right : List Assignment) (s : MachineState) :
    run (left++right) s = run right (run left s) := by
  induction left generalizing s with
  | nil => simp [run]
  | cons a left ih => simpa only [List.cons_append,run] using ih (applyAssignment a s)

theorem clearArguments_value (s : MachineState) (i : ℕ) (hi : 1505 ≤ i) (hi' : i ≤ 1530) :
    (run clearArguments s).indices i = 0 := by
  interval_cases i <;> simp [clearArguments,run,applyAssignment,value,destination]

theorem clearArguments_frame (s : MachineState) (i : ℕ) (hi : i < 1505 ∨ 1531 ≤ i) :
    (run clearArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [clearArguments,destination]
  omega

theorem scanArguments_values (s : MachineState) :
    let v := run scanArguments s
    v.indices 1140 = s.indices 1500 ∧ v.indices 1141 = s.indices 1501 ∧
      v.indices 1142 = s.indices 1600+s.indices 1502 ∧ v.indices 1143 = s.indices 1600+s.indices 1503 ∧
      v.indices 1550 = 0 ∧ (∀ i, 1505 ≤ i → i ≤ 1530 → v.indices i = 0) := by
  dsimp only
  have first : scanArguments.take 5 = [
      .literal 1550 0,.add 1140 1500 1550,.add 1141 1501 1550,
      .add 1142 1600 1502,.add 1143 1600 1503] := rfl
  have same : scanArguments = scanArguments.take 5++clearArguments := rfl
  rw [same,run_append]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [clearArguments_frame _ _ (Or.inl (by decide)),first]
    simp [run,applyAssignment,value,destination]
  · rw [clearArguments_frame _ _ (Or.inl (by decide)),first]
    simp [run,applyAssignment,value,destination]
  · rw [clearArguments_frame _ _ (Or.inl (by decide)),first]
    simp [run,applyAssignment,value,destination]
  · rw [clearArguments_frame _ _ (Or.inl (by decide)),first]
    simp [run,applyAssignment,value,destination]
  · rw [clearArguments_frame _ _ (Or.inr (by decide)),first]
    simp [run,applyAssignment,value,destination]
  · exact clearArguments_value _

theorem scalarProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute scalarProgram 8 s = some (scalarResult s) ∧ Halted scalarProgram (scalarResult s) := by
  constructor
  · simp [execute,step,scalarProgram,scalarResult,hpc]
  · rfl

theorem scalarResult_values (s : MachineState) :
    word (scalarResult s) 32 33 = 1 ∧ word (scalarResult s) 34 35 = word s 20 21 ∧
      word (scalarResult s) 36 37 = 0 ∧ word (scalarResult s) 38 39 = word s 22 23 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply Complex.ext <;> simp [word,scalarResult]

theorem scalarResult_frame (s : MachineState) (i : ℕ) (hi : 40 ≤ i) :
    (scalarResult s).registers i = s.registers i := by
  simp [scalarResult,Function.update_of_ne (by omega : i ≠ 32),Function.update_of_ne (by omega : i ≠ 33),
    Function.update_of_ne (by omega : i ≠ 34),Function.update_of_ne (by omega : i ≠ 35),
    Function.update_of_ne (by omega : i ≠ 36),Function.update_of_ne (by omega : i ≠ 37),
    Function.update_of_ne (by omega : i ≠ 38),Function.update_of_ne (by omega : i ≠ 39)]

theorem scanArguments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i)
    (hClear : i < 1505 ∨ 1531 ≤ i) (hZero : i ≠ 1550) :
    (run scanArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [scanArguments,clearArguments,destination]
  omega

theorem finishArguments_values (s : MachineState) (hZero : s.indices 1550 = 0) :
    (run finishArguments s).indices 1500 = s.indices 1130+1 ∧
      (run finishArguments s).indices 1501 = s.indices 16 ∧
      (run finishArguments s).indices 1510 = s.indices 1130 ∧
      (run finishArguments s).indices 1504 = s.indices 1601 := by
  simp [finishArguments,run,applyAssignment,value,destination,hZero]

theorem finishArguments_frame (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (h0 : i ≠ 1500) (h1 : i ≠ 1501) (h4 : i ≠ 1504) (h10 : i ≠ 1510) (h51 : i ≠ 1551) :
    (run finishArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [finishArguments,destination]
  omega

theorem startProgram_length : startProgram.length = 105 := by
  simp [startProgram,NLAPolynomialFirstReturn.sequence_length,program_length,scanArguments,clearArguments,
    finishArguments,scalarProgram,NLAPolynomialResultantInputScan.prefixProgram_length]

theorem startProgram_correct (N M : ℕ) (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ))
    (hg : g.degree < (M : WithBot ℕ)) (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    ∃ ticks final, execute startProgram ticks initial = some final ∧ Halted startProgram final ∧ final.pc = 104 ∧
      final.indices 1500 = f.natDegree+1 ∧ final.indices 1501 = (if g = 0 then 0 else g.natDegree+1) ∧
      final.indices 1500 ≤ N ∧ final.indices 1501 ≤ M ∧ final.indices 1501 ≤ final.indices 1500 ∧
      final.indices 1502 = initial.indices 1502 ∧ final.indices 1503 = initial.indices 1503 ∧
      final.indices 1504 = initial.indices 1601 ∧ final.indices 1510 = f.natDegree ∧
      (∀ i, 1505 ≤ i → i ≤ 1530 → i ≠ 1510 → final.indices i = 0) ∧
      word final 32 33 = 1 ∧ word final 34 35 = f.leadingCoeff ∧ word final 36 37 = 0 ∧ word final 38 39 = g.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1531 ≤ i → i ≠ 1550 → i ≠ 1551 → final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 12*(N+M)+78 := by
  let ready := run scanArguments initial
  obtain ⟨nR,mR,fR,gR,zeroR,clearR⟩ := scanArguments_values initial
  obtain ⟨ts,v,es,ss,pcS,degreeF,degreeG,leadF,leadG,zeroS,countG,memS,ixS,regS,costS⟩ :=
    NLAPolynomialResultantInputScan.scanProgram_correct N M
      (initial.indices 1600+initial.indices 1502) (initial.indices 1600+initial.indices 1503) f g hf hg
      {ready with pc := 0} rfl (nR.trans hN) (mR.trans hM) fR gR
      (by intro i hi;change readComplex ready.memory _ i = _;rw [show ready.memory = initial.memory from run_memory _ _];exact hFWords i hi)
      (by intro i hi;change readComplex ready.memory _ i = _;rw [show ready.memory = initial.memory from run_memory _ _];exact hGWords i hi)
  have highScan (i : ℕ) (hi : 1500 ≤ i) : v.indices i = ready.indices i :=
    ixS i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have oldNat (i : ℕ) (hi : 1500 ≤ i) (hClear : i < 1505 ∨ 1531 ≤ i) (hZero : i ≠ 1550) :
      v.indices i = initial.indices i := (highScan i hi).trans (scanArguments_frame initial i hi hClear hZero)
  have zeroV : v.indices 1550 = 0 := (highScan 1550 (by decide)).trans zeroR
  let finished := run finishArguments {v with pc := 0}
  let result := scalarResult {finished with pc := 0}
  obtain ⟨nF,mF,degreeF',workF⟩ := finishArguments_values {v with pc := 0} zeroV
  have countFResult : result.indices 1500 = f.natDegree+1 := nF.trans (congrArg (·+1) degreeF)
  have countGResult : result.indices 1501 = (if g = 0 then 0 else g.natDegree+1) := mF.trans countG
  have firstBound : f.natDegree+1 ≤ N := by
    have h : f.natDegree < N := by rw [degree_eq_natDegree hNonzero] at hf;exact_mod_cast hf
    omega
  have secondBound : (if g = 0 then 0 else g.natDegree+1) ≤ M := by
    by_cases h : g = 0
    · simp [h]
    · have hDegree : g.natDegree < M := by rw [degree_eq_natDegree h] at hg;exact_mod_cast hg
      simp [h]
      omega
  have secondFirst : (if g = 0 then 0 else g.natDegree+1) ≤ f.natDegree+1 := by split_ifs <;> omega
  obtain ⟨weightR,firstR,unusedR,secondR⟩ := scalarResult_values {finished with pc := 0}
  have leadingFinished : word finished 20 21 = f.leadingCoeff ∧ word finished 22 23 = g.leadingCoeff := by
    have hReg : finished.registers = v.registers := run_reals _ _
    simpa only [word,hReg] using And.intro leadF leadG
  obtain ⟨el,sl⟩ := scalarProgram_correct {finished with pc := 0} rfl
  obtain ⟨ef,sf,pcF⟩ := program_correct finishArguments {v with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct scanArguments initial hpc
  have tail := sequence_execute (program finishArguments) scalarProgram 5 8 {v with pc := 0} finished result ef sf el sl
  have middle := sequence_execute (NLAPolynomialResultantInputScan.prefixProgram [.halt])
    (sequence (program finishArguments) scalarProgram) ts (5+1+8) {ready with pc := 0} v
    (relocateState (program finishArguments).length result) es ss tail.1 tail.2
  have all := sequence_execute (program scanArguments)
    (sequence (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence (program finishArguments) scalarProgram))
    31 (ts+1+(5+1+8)) initial ready
    (relocateState (NLAPolynomialResultantInputScan.prefixProgram [.halt]).length
      (relocateState (program finishArguments).length result)) ea sa middle.1 middle.2
  refine ⟨31+1+(ts+1+(5+1+8)),_,all.1,all.2,?_,countFResult,countGResult,?_,?_,?_,?_,?_,?_,?_,?_,weightR,?_,unusedR,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,scanArguments,clearArguments,finishArguments,
      NLAPolynomialResultantInputScan.prefixProgram_length,result,scalarResult]
  · exact countFResult.trans_le firstBound
  · exact countGResult.trans_le secondBound
  · change result.indices 1501 ≤ result.indices 1500
    rw [countGResult,countFResult]
    exact secondFirst
  · exact (finishArguments_frame _ 1502 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (oldNat 1502 (by decide) (Or.inl (by decide)) (by decide))
  · exact (finishArguments_frame _ 1503 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (oldNat 1503 (by decide) (Or.inl (by decide)) (by decide))
  · exact workF.trans (oldNat 1601 (by decide) (Or.inr (by decide)) (by decide))
  · exact degreeF'.trans degreeF
  · intro i hi hi' h10
    exact (finishArguments_frame _ i (by omega) (by omega) (by omega) (by omega) h10 (by omega)).trans
      ((highScan i (by omega)).trans (clearR i hi hi'))
  · exact firstR.trans leadingFinished.1
  · exact secondR.trans leadingFinished.2
  · change result.memory = initial.memory
    exact (run_memory finishArguments {v with pc := 0}).trans (memS.trans (run_memory scanArguments initial))
  · intro i hi h50 h51
    exact (finishArguments_frame _ i (by omega) (by omega) (by omega) (by omega) (by omega) h51).trans
      (oldNat i (by omega) (Or.inr hi) h50)
  · intro i hi
    exact (scalarResult_frame _ i hi).trans ((congrFun (run_reals finishArguments {v with pc := 0}) i).trans
      ((regS i (by omega)).trans (congrFun (run_reals scanArguments initial) i)))

theorem startProgram_in_caller (before after : Program) (stop : Instruction) (N M : ℕ)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    ∃ ticks final, execute (embedProgram before startProgram after stop) ticks initial = some final ∧
      (embedProgram before startProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+104 ∧
      final.indices 1500 = f.natDegree+1 ∧ final.indices 1501 = (if g = 0 then 0 else g.natDegree+1) ∧
      final.indices 1500 ≤ N ∧ final.indices 1501 ≤ M ∧ final.indices 1501 ≤ final.indices 1500 ∧
      final.indices 1502 = initial.indices 1502 ∧ final.indices 1503 = initial.indices 1503 ∧
      final.indices 1504 = initial.indices 1601 ∧ final.indices 1510 = f.natDegree ∧
      (∀ i, 1505 ≤ i → i ≤ 1530 → i ≠ 1510 → final.indices i = 0) ∧
      word final 32 33 = 1 ∧ word final 34 35 = f.leadingCoeff ∧ word final 36 37 = 0 ∧ word final 38 39 = g.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1531 ≤ i → i ≠ 1550 → i ≠ 1551 → final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 12*(N+M)+78 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := startProgram_correct N M f g hf hg hNonzero hOrder
    {initial with pc := 0} rfl hN hM hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before startProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,embedProgram_halt_target before startProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialHalfGcdNodeStart
end
