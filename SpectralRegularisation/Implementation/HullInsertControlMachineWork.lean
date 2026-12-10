module

public import SpectralRegularisation.Implementation.HullStackPairLoaderMachineWork
public import SpectralRegularisation.Implementation.HullPowerOrientationMachineWork
public import SpectralRegularisation.Implementation.HullStackPushMachineWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullInsertControlMachine

open DeterministicSpectralRegularisation NLAHullWordStack NLAUpperHullGeometry
open NLAHullStackPairLoaderMachine (loaderProgram loaderProgram_length loaderProgram_in_caller)
open NLAHullPowerOrientationMachine (orientationProgram orientationProgram_length orientationProgram_in_caller removable_power_iff logVertex)
open NLAHullStackPushMachine (pushProgram pushProgram_length pushProgram_in_caller)
open scoped Classical

def loaderBefore : Program := [
  .indexLiteral 178 2 1,.literal 231 1 2,.indexBranchLT 170 178 135 3]

def pushAfter : Program := [.indexSub 170 170 177 2] ++
  pushProgram.map (relocateInstruction 135 .halt)

def loaderAfter : Program := orientationProgram.map
  (relocateInstruction 56 (.branchLT 230 231 135 134)) ++ pushAfter

/-- A fixed monotone-stack insertion controller. All chord tests, stack
    reads, natural-word decoding, pops and paired-word writes are charged. -/
def insertProgram : Program := embedProgram loaderBefore loaderProgram loaderAfter (.indexLiteral 186 0 56)

def orientationBefore : Program := loaderBefore ++ loaderProgram.map
  (relocateInstruction 3 (.indexLiteral 186 0 56))

def pushBefore : Program := orientationBefore ++ orientationProgram.map
  (relocateInstruction 56 (.branchLT 230 231 135 134)) ++ [.indexSub 170 170 177 2]

theorem loaderBefore_length : loaderBefore.length = 3 := by decide
theorem orientationBefore_length : orientationBefore.length = 56 := by decide
theorem pushBefore_length : pushBefore.length = 135 := by decide
theorem insertProgram_length : insertProgram.length = 145 := by decide

theorem insertProgram_as_orientation : insertProgram =
    embedProgram orientationBefore orientationProgram pushAfter (.branchLT 230 231 135 134) := by rfl

theorem insertProgram_as_push : insertProgram = embedProgram pushBefore pushProgram [] .halt := by rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute insertProgram 2 s = some {s with
      pc := 2
      indices := Function.update s.indices 178 2
      registers := Function.update s.registers 231 1} := by
  simp [execute,step,insertProgram,embedProgram,loaderBefore,hpc]

theorem guard_execute (s : MachineState) (hpc : s.pc = 2) :
    execute insertProgram 1 s = some {s with pc := if s.indices 170 < s.indices 178 then 135 else 3} := by
  simp [execute,step,insertProgram,embedProgram,loaderBefore,hpc]

theorem orientation_jump_execute (s : MachineState) (hpc : s.pc = 55)
    (hFetch : insertProgram[s.pc]? = some (.indexLiteral 186 0 56)) :
    execute insertProgram 1 s = some {s with pc := 56,indices := Function.update s.indices 186 0} := by
  simp [execute,step,hFetch]

theorem decision_execute (s : MachineState) (hpc : s.pc = 133)
    (hFetch : insertProgram[s.pc]? = some (.branchLT 230 231 135 134)) :
    execute insertProgram 1 s = some {s with pc := if s.registers 230 < s.registers 231 then 135 else 134} := by
  simp [execute,step,hFetch]

theorem pop_execute (s : MachineState) (hpc : s.pc = 134) :
    execute insertProgram 1 s = some {s with
      pc := 2
      indices := Function.update s.indices 170 (s.indices 170-s.indices 177)} := by
  rw [insertProgram_as_orientation]
  simp [execute,step,embedProgram,List.getElem?_append,orientationBefore_length,
    orientationProgram_length,pushAfter,hpc]

/-- One complete ordinary-memory load and chord decision, before executing
    the final branch. The ghost stack only specifies existing memory words. -/
theorem chord_round (a b v : WordVertex) (rest : List WordVertex) (base m : ℕ)
    (ha : a.1 ≤ m) (hb : b.1 ≤ m) (hv : v.1 ≤ m)
    (hab : a.1 < b.1) (hbv : b.1 < v.1)
    (hax : 0 < a.2) (hbx : 0 < b.2) (hvx : 0 < v.2)
    (initial : MachineState) (hpc : initial.pc = 3)
    (hCount : initial.indices 170 = (b :: a :: rest).length)
    (hBase : initial.indices 171 = base) (hIndex : initial.indices 172 = v.1)
    (hWord : initial.registers 227 = v.2)
    (hRep : StackRep initial.memory base (b :: a :: rest)) :
    ∃ steps final, execute insertProgram steps initial = some final ∧ final.pc = 133 ∧
      insertProgram[final.pc]? = some (.branchLT 230 231 135 134) ∧
      final.registers 230 = (if removable (toLogVertex a) (toLogVertex b) (toLogVertex v) then 1 else 0) ∧
      final.indices 177 = 1 ∧ final.indices 178 = 2 ∧ final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 160 → i ≠ 161 → i ≠ 162 → i ≠ 163 → i ≠ 164 → i ≠ 165 →
        i ≠ 177 → i ≠ 178 → i ≠ 181 → i ≠ 183 → i ≠ 186 → final.indices i = initial.indices i) ∧
      (∀ i, 6 ≤ i → i ≠ 225 → i ≠ 226 → i ≠ 228 → i ≠ 230 → final.registers i = initial.registers i) ∧
      steps ≤ 61*Nat.clog 2 (m+1)+78 := by
  classical
  obtain ⟨t1,s1,hRun1,hStop1,hPc1,hA,hB,hC,hX,hY,hOne,hTwo,hZero,hMem1,hIx1,hReg1,ht1⟩ :=
    loaderProgram_in_caller loaderBefore loaderAfter (.indexLiteral 186 0 56) a b rest base v.1 initial
      (by simpa [loaderBefore_length] using hpc) hCount hBase hIndex hRep
  change execute insertProgram t1 initial = some s1 at hRun1
  change insertProgram[s1.pc]? = some (.indexLiteral 186 0 56) at hStop1
  have hPc55 : s1.pc = 55 := by simpa [loaderBefore_length] using hPc1
  let started : MachineState := {s1 with pc := 56,indices := Function.update s1.indices 186 0}
  have hBridge : execute insertProgram 1 s1 = some started := orientation_jump_execute s1 hPc55 hStop1
  obtain ⟨t2,s2,hRun2,hStop2,hPc2,hPower,hProduct,hFlag,hMem2,hIx2,hReg2,ht2⟩ :=
    orientationProgram_in_caller orientationBefore pushAfter (.branchLT 230 231 135 134)
      a.1 b.1 v.1 started (by simp [started,orientationBefore_length])
      (by simpa [started] using hA) (by simpa [started] using hB) (by simpa [started] using hC)
  rw [← insertProgram_as_orientation] at hRun2 hStop2
  have hPc133 : s2.pc = 133 := by simpa [orientationBefore_length] using hPc2
  have hVWord : started.registers 227 = v.2 := (hReg1 227 (by omega) (by omega) (by omega)).trans hWord
  change s1.registers 227 = v.2 at hVWord
  have hFlagWords : s2.registers 230 = (if a.2^(v.1-b.1)*v.2^(b.1-a.1) < b.2^(v.1-a.1) then 0 else 1) := by
    simpa only [started,hX,hY,hVWord] using hFlag
  have hRem : removable (toLogVertex a) (toLogVertex b) (toLogVertex v) ↔
      b.2^(v.1-a.1) ≤ a.2^(v.1-b.1)*v.2^(b.1-a.1) :=
    removable_power_iff a.1 b.1 v.1 hab hbv a.2 b.2 v.2 hax hbx hvx
  have hDecision : s2.registers 230 =
      (if removable (toLogVertex a) (toLogVertex b) (toLogVertex v) then 1 else 0) := by
    rw [hFlagWords]
    by_cases h : removable (toLogVertex a) (toLogVertex b) (toLogVertex v)
    · simp [h,not_lt.mpr (hRem.mp h)]
    · simp [h,lt_of_not_ge (mt hRem.mpr h)]
  have hTrace : execute insertProgram (t1+1+t2) initial = some s2 := by
    rw [execute_add,execute_add,hRun1,Option.bind_some,hBridge,Option.bind_some]
    exact hRun2
  have h1 := Nat.clog_mono_right 2 (Nat.add_le_add_right ha 1)
  have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right hb 1)
  have h3 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le v.1 b.1).trans hv) 1)
  have h4 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le b.1 a.1).trans hb) 1)
  have h5 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le v.1 a.1).trans hv) 1)
  refine ⟨t1+1+t2,s2,hTrace,hPc133,hStop2,hDecision,?_,?_,hMem2.trans hMem1,?_,?_,by omega⟩
  · simpa [started] using (hIx2 177 (by omega) (by omega) (by omega) (by omega)).trans hOne
  · simpa [started] using (hIx2 178 (by omega) (by omega) (by omega) (by omega)).trans hTwo
  · intro i hi hi160 hi161 hi162 hi163 hi164 hi165 hi177 hi178 hi181 hi183 hi186
    rw [hIx2 i hi hi163 hi164 hi165]
    simp only [started,Function.update_of_ne hi186]
    exact hIx1 i hi hi160 hi161 hi162 hi177 hi178 hi181 hi183 hi186
  · intro i hi hi225 hi226 hi228 hi230
    rw [hReg2 i hi hi228 hi230]
    exact hReg1 i (by omega) hi225 hi226

end NLAHullInsertControlMachine

end
