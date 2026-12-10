module

public import SpectralRegularisation.Implementation.HullCoefficientScanControlWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullCoefficientScanLoop

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullCoefficientStream
open NLAHullCoefficientScanControl
open NLAHullInsertControlMachine (insertProgram insertProgram_length)
open scoped Classical

structure ScanInputs (inputBase stackBase count position stackLength : ℕ) (s : MachineState) : Prop where
  input : s.indices 174 = inputBase
  stack : s.indices 171 = stackBase
  limit : s.indices 175 = count
  position : s.indices 173 = position
  length : s.indices 170 = stackLength
  zeroIndex : s.indices 179 = 0
  zeroField : s.registers 232 = 0

def InputWords (reference memory : ℕ → ℝ) (inputBase count : ℕ) : Prop :=
  ∀ a, inputBase ≤ a → a < inputBase+2*count → memory a = reference a

def StackFrame (stackBase count : ℕ) (s t : MachineState) : Prop :=
  ∀ a, a < stackBase ∨ stackBase+2*count ≤ a → t.memory a = s.memory a

def indexScratch : List ℕ := [160,161,162,163,164,165,170,172,173,177,178,179,181,182,183,184,185,186]
def registerScratch : List ℕ := [225,226,227,228,230,231,232,233,234]

def IndexFrame (s t : MachineState) : Prop :=
  ∀ i, 5 ≤ i → i ∉ indexScratch → t.indices i = s.indices i

def RegisterFrame (s t : MachineState) : Prop :=
  ∀ i, 6 ≤ i → i ∉ registerScratch → t.registers i = s.registers i

theorem inputWords_preserved (reference : ℕ → ℝ) (inputBase stackBase count : ℕ)
    (s t : MachineState) (hInput : InputWords reference s.memory inputBase count)
    (hFrame : StackFrame stackBase count s t)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase) :
    InputWords reference t.memory inputBase count := by
  intro a ha hl
  exact (hFrame a (by rcases hDisjoint with h|h; exact Or.inl (by omega); exact Or.inr (by omega))).trans
    (hInput a ha hl)

theorem squareWord_of_input (reference : ℕ → ℝ) (inputBase count j : ℕ)
    (s : MachineState) (hInput : InputWords reference s.memory inputBase count) (hj : j < count) :
    squareWord s.memory inputBase j = squareWord reference inputBase j := by
  apply squareWord_congr
  · exact hInput _ (by omega) (by omega)
  · exact hInput _ (by omega) (by omega)

theorem ScanInputs.coefficientReady {inputBase stackBase count j length : ℕ} {s : MachineState}
    (h : ScanInputs inputBase stackBase count j length s) :
    ScanInputs inputBase stackBase count j length (coefficientReady s) := by
  rcases h with ⟨hInput,hStack,hLimit,hPosition,hLength,hZeroIndex,hZeroField⟩
  constructor <;> simp [NLAHullCoefficientScanControl.coefficientReady,hInput,hStack,hLimit,hPosition,hLength,hZeroIndex,hZeroField]

theorem ScanInputs.after_insert {inputBase stackBase count j length newLength : ℕ} {s t : MachineState}
    (h : ScanInputs inputBase stackBase count j length s)
    (hCount : t.indices 170 = newLength) (hIx : NLAHullInsertLoopMachine.IndexFrame s t)
    (hReg : ∀ i, 6 ≤ i → i ∉ NLAHullInsertLoopMachine.registerScratch → i ≠ 231 → t.registers i = s.registers i) :
    ScanInputs inputBase stackBase count j newLength t := by
  refine ⟨?_,?_,?_,?_,hCount,?_,?_⟩
  · exact (hIx 174 (by decide) (by decide)).trans h.input
  · exact (hIx 171 (by decide) (by decide)).trans h.stack
  · exact (hIx 175 (by decide) (by decide)).trans h.limit
  · exact (hIx 173 (by decide) (by decide)).trans h.position
  · exact (hIx 179 (by decide) (by decide)).trans h.zeroIndex
  · exact (hReg 232 (by decide) (by decide) (by decide)).trans h.zeroField

def advanced (s : MachineState) : MachineState :=
  {s with pc := 6,indices := Function.update (Function.update s.indices 177 1) 173 (s.indices 173+1)}

theorem ScanInputs.advanced {inputBase stackBase count j length : ℕ} {s : MachineState}
    (h : ScanInputs inputBase stackBase count j length s) :
    ScanInputs inputBase stackBase count (j+1) length (advanced s) := by
  rcases h with ⟨hInput,hStack,hLimit,hPosition,hLength,hZeroIndex,hZeroField⟩
  constructor <;> simp [NLAHullCoefficientScanLoop.advanced,hInput,hStack,hLimit,hPosition,hLength,hZeroIndex,hZeroField]

theorem advanced_one (s : MachineState) : (advanced s).indices 177 = 1 := by simp [advanced]

theorem advanced_two (s : MachineState) : (advanced s).indices 178 = s.indices 178 := by simp [advanced]

theorem ScanInputs.with_pc {inputBase stackBase count j length : ℕ} {s : MachineState}
    (h : ScanInputs inputBase stackBase count j length s) (pc : ℕ) :
    ScanInputs inputBase stackBase count j length {s with pc := pc} :=
  ⟨h.input,h.stack,h.limit,h.position,h.length,h.zeroIndex,h.zeroField⟩

theorem stackFrame_trans {base count : ℕ} {s t u : MachineState}
    (hst : StackFrame base count s t) (htu : StackFrame base count t u) : StackFrame base count s u := by
  intro address hAddress
  exact (htu address hAddress).trans (hst address hAddress)

theorem indexFrame_trans {s t u : MachineState} (hst : IndexFrame s t) (htu : IndexFrame t u) :
    IndexFrame s u := by intro i hi hn; exact (htu i hi hn).trans (hst i hi hn)

theorem registerFrame_trans {s t u : MachineState} (hst : RegisterFrame s t) (htu : RegisterFrame t u) :
    RegisterFrame s u := by intro i hi hn; exact (htu i hi hn).trans (hst i hi hn)

theorem coefficientReady_indexFrame (s : MachineState) : IndexFrame s (coefficientReady s) := by
  intro i hi hn
  have h172 : i ≠ 172 := by simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn; omega
  have h184 : i ≠ 184 := by simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn; omega
  have h185 : i ≠ 185 := by simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn; omega
  simp [NLAHullCoefficientScanControl.coefficientReady,Function.update_of_ne h172,
    Function.update_of_ne h184,Function.update_of_ne h185]

theorem coefficientReady_registerFrame (s : MachineState) : RegisterFrame s (coefficientReady s) := by
  intro i hi hn
  simp only [registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp [NLAHullCoefficientScanControl.coefficientReady,Function.update_of_ne (by omega : i ≠ 227),
    Function.update_of_ne (by omega : i ≠ 233),Function.update_of_ne (by omega : i ≠ 234)]

theorem advanced_indexFrame (s : MachineState) : IndexFrame s (advanced s) := by
  intro i hi hn
  simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp [advanced,Function.update_of_ne (by omega : i ≠ 173),Function.update_of_ne (by omega : i ≠ 177)]

theorem insertion_indexFrame {s t : MachineState} (h : NLAHullInsertLoopMachine.IndexFrame s t) :
    IndexFrame s t := by
  intro i hi hn
  apply h i hi
  simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp only [NLAHullInsertLoopMachine.indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem insertion_registerFrame {s t : MachineState}
    (h : ∀ i, 6 ≤ i → i ∉ NLAHullInsertLoopMachine.registerScratch → i ≠ 231 → t.registers i = s.registers i) :
    RegisterFrame s t := by
  intro i hi hn
  simp only [registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  apply h i hi
  · simp only [NLAHullInsertLoopMachine.registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  · omega

def target (reference : ℕ → ℝ) (inputBase start remaining : ℕ) (stack : List WordVertex) : List WordVertex :=
  scanWords (supportVertices reference inputBase start remaining) stack

structure ScanResult (reference : ℕ → ℝ) (inputBase stackBase count start remaining : ℕ)
    (stack : List WordVertex) (s t : MachineState) : Prop where
  halted : Halted scanProgram t
  pc : t.pc = 163
  inputs : ScanInputs inputBase stackBase count count (target reference inputBase start remaining stack).length t
  representation : StackRep t.memory stackBase (target reference inputBase start remaining stack)
  memory : StackFrame stackBase count s t
  indices : IndexFrame s t
  registers : RegisterFrame s t

def selected (s : MachineState) : MachineState :=
  let loaded := coefficientReady {s with pc := 7}
  {loaded with pc := if loaded.registers 232 < loaded.registers 227 then 17 else 161}

theorem selected_execute (inputBase stackBase count j length : ℕ) (s : MachineState)
    (hReady : ScanInputs inputBase stackBase count j length s) (hpc : s.pc = 6)
    (hj : j < count) (hOne : s.indices 177 = 1) (hTwo : s.indices 178 = 2) :
    execute scanProgram 11 s = some (selected s) := by
  let entered : MachineState := {s with pc := 7}
  have hGuard : execute scanProgram 1 s = some entered := by
    simpa [hReady.position,hReady.limit,hj,entered] using scanGuard_execute s hpc
  have hLoad : execute scanProgram 9 entered = some (coefficientReady entered) :=
    coefficientReady_execute entered rfl hOne hTwo hReady.zeroIndex
  have hChoice := coefficientDecision_execute (coefficientReady entered) rfl
  rw [show 11 = 1+9+1 by decide,execute_add,execute_add,hGuard,Option.bind_some,hLoad,Option.bind_some]
  exact hChoice

theorem ScanInputs.selected {inputBase stackBase count j length : ℕ} {s : MachineState}
    (hReady : ScanInputs inputBase stackBase count j length s) :
    ScanInputs inputBase stackBase count j length (selected s) :=
  ((hReady.with_pc 7).coefficientReady).with_pc _

theorem selected_word {inputBase stackBase count j length : ℕ} {s : MachineState}
    (hReady : ScanInputs inputBase stackBase count j length s) :
    (selected s).registers 227 = squareWord s.memory inputBase j := by
  simpa only [selected,hReady.input,hReady.position] using coefficientReady_word {s with pc := 7}

theorem selected_index {inputBase stackBase count j length : ℕ} {s : MachineState}
    (hReady : ScanInputs inputBase stackBase count j length s) : (selected s).indices 172 = j := by
  simp [selected,NLAHullCoefficientScanControl.coefficientReady,hReady.position]

theorem selected_pc {inputBase stackBase count j length : ℕ} {s : MachineState}
    (hReady : ScanInputs inputBase stackBase count j length s) :
    (selected s).pc = if 0 < squareWord s.memory inputBase j then 17 else 161 := by
  have hWord := selected_word hReady
  change (coefficientReady {s with pc := 7}).registers 227 = _ at hWord
  have hZero := hReady.selected.zeroField
  change (coefficientReady {s with pc := 7}).registers 232 = 0 at hZero
  simp only [selected,hZero,hWord]

theorem selected_indexFrame (s : MachineState) : IndexFrame s (selected s) := by
  intro i hi hn
  exact coefficientReady_indexFrame {s with pc := 7} i hi hn

theorem selected_registerFrame (s : MachineState) : RegisterFrame s (selected s) := by
  intro i hi hn
  exact coefficientReady_registerFrame {s with pc := 7} i hi hn

theorem scan_loop_correct (remaining : ℕ) (reference : ℕ → ℝ) (inputBase stackBase count : ℕ)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase) :
    ∀ (j : ℕ) (stack : List WordVertex) (s : MachineState), j+remaining = count →
      s.pc = 6 → ScanInputs inputBase stackBase count j stack.length s →
      s.indices 177 = 1 → s.indices 178 = 2 →
      (∀ a ∈ stack, 0 < a.2) → stack.Pairwise (fun b a => a.1 < b.1) →
      (∀ a ∈ stack, a.1 < j) → stack.length ≤ j → StackRep s.memory stackBase stack →
      InputWords reference s.memory inputBase count →
      ∃ steps final, execute scanProgram steps s = some final ∧
        ScanResult reference inputBase stackBase count j remaining stack s final ∧
        steps ≤ 15*remaining+1+
          (stack.length+2*(supportVertices reference inputBase j remaining).length-
            (target reference inputBase j remaining stack).length)*NLAHullInsertLoopMachine.unitCost count := by
  induction remaining with
  | zero =>
    intro j stack s hSum hpc hReady hOne hTwo hPositive hOrder hBelow hLength hRep hInput
    have hJ : j = count := by omega
    let final : MachineState := {s with pc := 163}
    have hGuard : execute scanProgram 1 s = some final := by
      simpa [hReady.position,hReady.limit,hJ,final] using scanGuard_execute s hpc
    refine ⟨1,final,hGuard,⟨scan_halted final rfl,rfl,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa only [target,supportVertices,scanWords,hJ] using hReady.with_pc 163
    · simpa only [target,supportVertices,scanWords] using hRep
    · intro a ha; rfl
    · intro i hi hn; rfl
    · intro i hi hn; rfl
    · simp [target,supportVertices,scanWords]
  | succ remaining ih =>
    intro j stack s hSum hpc hReady hOne hTwo hPositive hOrder hBelow hLength hRep hInput
    have hj : j < count := by omega
    let mid := selected s
    have hPrefix : execute scanProgram 11 s = some mid :=
      selected_execute inputBase stackBase count j stack.length s hReady hpc hj hOne hTwo
    have hMidReady : ScanInputs inputBase stackBase count j stack.length mid := hReady.selected
    have hMidIx : IndexFrame s mid := selected_indexFrame s
    have hMidReg : RegisterFrame s mid := selected_registerFrame s
    have hMidMemory : mid.memory = s.memory := rfl
    have hMidTwo : mid.indices 178 = 2 := by
      simpa [mid,selected,NLAHullCoefficientScanControl.coefficientReady] using hTwo
    have hSquare := squareWord_of_input reference inputBase count j s hInput hj
    have hMidWord : mid.registers 227 = squareWord reference inputBase j := (selected_word hReady).trans hSquare
    have hMidIndex : mid.indices 172 = j := selected_index hReady
    have hMidPc : mid.pc = if 0 < squareWord reference inputBase j then 17 else 161 := by
      simpa only [hSquare] using selected_pc hReady
    by_cases hPos : 0 < squareWord reference inputBase j
    · let v := coefficientVertex reference inputBase j
      let newStack := insertWord stack v
      have hPc17 : mid.pc = scanPrefix.length := by simpa [hPos,scanPrefix_length] using hMidPc
      have hRepMid : StackRep mid.memory stackBase stack := hRep
      obtain ⟨insertTicks,inserted,hInsertRun,hInsertStop,hInsertPc,hInsertCount,hInsertRep,hInsertTwo,
          hInsertMemory,hInsertIx,hInsertReg,hInsertCost⟩ :=
        NLAHullInsertLoopMachine.insertProgram_in_caller scanPrefix [.indexAdd 173 173 177 6,.halt]
          (.indexLiteral 177 1 162) stack v stackBase count hPos (by exact hj.le)
          hPositive hOrder hBelow (by intro a ha; exact (hBelow a ha).le.trans hj.le)
          mid hPc17 hMidReady.length hMidReady.stack hMidIndex hMidWord hRepMid
      change execute scanProgram insertTicks mid = some inserted at hInsertRun
      have hPc161 : inserted.pc = 161 := by simpa [scanPrefix_length] using hInsertPc
      have hInsertedReady : ScanInputs inputBase stackBase count j newStack.length inserted :=
        hMidReady.after_insert hInsertCount hInsertIx hInsertReg
      have hInsertionFrame : StackFrame stackBase count mid inserted := by
        intro a ha
        apply hInsertMemory a
        rcases ha with ha|ha
        · exact Or.inl ha
        · exact Or.inr (by omega)
      have hInsertedFrame : StackFrame stackBase count s inserted := by
        intro a ha
        exact (hInsertionFrame a ha).trans (congrFun hMidMemory a)
      have hInsertedIx := indexFrame_trans hMidIx (insertion_indexFrame hInsertIx)
      have hInsertedReg := registerFrame_trans hMidReg (insertion_registerFrame hInsertReg)
      let next := advanced inserted
      have hAdvance : execute scanProgram 2 inserted = some next := scanAdvance_execute inserted hPc161
      have hNextReady : ScanInputs inputBase stackBase count (j+1) newStack.length next := hInsertedReady.advanced
      have hNextFrame : StackFrame stackBase count s next := hInsertedFrame
      have hNextIx := indexFrame_trans hInsertedIx (advanced_indexFrame inserted)
      have hNextReg : RegisterFrame s next := hInsertedReg
      have hNextInput := inputWords_preserved reference inputBase stackBase count s next hInput hNextFrame hDisjoint
      have hNewLength : newStack.length ≤ stack.length+1 := insertWord_length_le stack v
      have hNewPositive : ∀ a ∈ newStack, 0 < a.2 := insertWord_positive stack v hPositive hPos
      have hNewOrder : newStack.Pairwise (fun b a => a.1 < b.1) := insertWord_ordered stack v hOrder hBelow
      have hNewBelow : ∀ a ∈ newStack, a.1 < j+1 := by
        intro a ha
        rcases insertWord_contains stack v a ha with rfl|ha
        · change j < j+1
          omega
        · exact (hBelow a ha).trans (by omega)
      obtain ⟨u,final,hTail,hFinal,hu⟩ := ih (j+1) newStack next (by omega) rfl hNextReady
        (advanced_one inserted) ((advanced_two inserted).trans hInsertTwo)
        hNewPositive hNewOrder hNewBelow (by omega) hInsertRep hNextInput
      have hSupport : supportVertices reference inputBase j (remaining+1) =
          v :: supportVertices reference inputBase (j+1) remaining := by rw [supportVertices,if_pos hPos]
      have hTarget : target reference inputBase j (remaining+1) stack =
          target reference inputBase (j+1) remaining newStack := by
        unfold target
        rw [hSupport]
        rfl
      have hTrace : execute scanProgram (11+insertTicks+2+u) s = some final := by
        rw [execute_add,execute_add,execute_add,hPrefix,Option.bind_some,hInsertRun,Option.bind_some,hAdvance,Option.bind_some]
        exact hTail
      refine ⟨11+insertTicks+2+u,final,hTrace,⟨hFinal.halted,hFinal.pc,?_,?_,
        stackFrame_trans hNextFrame hFinal.memory,indexFrame_trans hNextIx hFinal.indices,
        registerFrame_trans hNextReg hFinal.registers⟩,?_⟩
      · simpa only [hTarget] using hFinal.inputs
      · simpa only [hTarget] using hFinal.representation
      · have hTargetLength : (target reference inputBase (j+1) remaining newStack).length ≤
            newStack.length+(supportVertices reference inputBase (j+1) remaining).length := by
          have h := scanWords_length_balance (supportVertices reference inputBase (j+1) remaining) newStack
          unfold target
          omega
        rw [hSupport,List.length_cons,hTarget]
        have hCoefficient : stack.length+2*((supportVertices reference inputBase (j+1) remaining).length+1)-
            (target reference inputBase (j+1) remaining newStack).length =
            (stack.length+2-newStack.length)+
              (newStack.length+2*(supportVertices reference inputBase (j+1) remaining).length-
                (target reference inputBase (j+1) remaining newStack).length) := by omega
        rw [hCoefficient,Nat.add_mul]
        change insertTicks ≤ 2+(stack.length+2-newStack.length)*NLAHullInsertLoopMachine.unitCost count at hInsertCost
        omega
    · have hPc161 : mid.pc = 161 := by simpa [hPos] using hMidPc
      let next := advanced mid
      have hAdvance : execute scanProgram 2 mid = some next := scanAdvance_execute mid hPc161
      have hNextReady : ScanInputs inputBase stackBase count (j+1) stack.length next := hMidReady.advanced
      have hNextIx := indexFrame_trans hMidIx (advanced_indexFrame mid)
      have hNextReg : RegisterFrame s next := hMidReg
      have hNextInput : InputWords reference next.memory inputBase count := hInput
      obtain ⟨u,final,hTail,hFinal,hu⟩ := ih (j+1) stack next (by omega) rfl hNextReady
        (advanced_one mid) ((advanced_two mid).trans hMidTwo) hPositive hOrder
        (by intro a ha; exact (hBelow a ha).trans (by omega)) (by omega) hRep hNextInput
      have hSupport : supportVertices reference inputBase j (remaining+1) =
          supportVertices reference inputBase (j+1) remaining := by rw [supportVertices,if_neg hPos]
      have hTarget : target reference inputBase j (remaining+1) stack =
          target reference inputBase (j+1) remaining stack := by simp only [target,hSupport]
      have hTrace : execute scanProgram (11+2+u) s = some final := by
        rw [execute_add,execute_add,hPrefix,Option.bind_some,hAdvance,Option.bind_some]
        exact hTail
      refine ⟨11+2+u,final,hTrace,⟨hFinal.halted,hFinal.pc,?_,?_,?_,
        indexFrame_trans hNextIx hFinal.indices,registerFrame_trans hNextReg hFinal.registers⟩,?_⟩
      · simpa only [hTarget] using hFinal.inputs
      · simpa only [hTarget] using hFinal.representation
      · intro address hAddress
        exact hFinal.memory address hAddress
      · rw [hSupport,hTarget]
        omega

/-- Complete hull scan from arbitrary ordinary complex coefficient words.
    No support list, positive-word witness, stack, trace or hull is supplied
    as machine input; all are derived by the fixed 164-entry controller. -/
theorem scanProgram_correct (inputBase stackBase count : ℕ)
    (s : MachineState) (hpc : s.pc = 0) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = count)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase) :
    ∃ steps final, execute scanProgram steps s = some final ∧ Halted scanProgram final ∧
      final.pc = 163 ∧ final.indices 173 = count ∧
      final.indices 170 = (target s.memory inputBase 0 count []).length ∧
      StackRep final.memory stackBase (target s.memory inputBase 0 count []) ∧
      StackFrame stackBase count s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(count+1)*(Nat.clog 2 (count+1)+1) := by
  have hReady : ScanInputs inputBase stackBase count 0 0 (scanReady s) := by
    constructor <;> simp [scanReady,hInputBase,hStackBase,hCount]
  obtain ⟨t,final,hLoop,hFinal,ht⟩ := scan_loop_correct count s.memory inputBase stackBase count hDisjoint
    0 [] (scanReady s) (by omega) rfl hReady (by simp [scanReady]) (by simp [scanReady])
    (by simp) (by simp) (by simp) (by simp) trivial (by intro address ha hl; rfl)
  have hTrace : execute scanProgram (6+t) s = some final := by
    rw [execute_add,scanReady_execute s hpc,Option.bind_some]
    exact hLoop
  refine ⟨6+t,final,hTrace,hFinal.halted,hFinal.pc,hFinal.inputs.position,hFinal.inputs.length,
    hFinal.representation,hFinal.memory,?_,?_,?_⟩
  · intro i hi hn
    rw [hFinal.indices i hi hn]
    simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    simp [scanReady,Function.update_of_ne (by omega : i ≠ 170),Function.update_of_ne (by omega : i ≠ 173),
      Function.update_of_ne (by omega : i ≠ 177),Function.update_of_ne (by omega : i ≠ 178),
      Function.update_of_ne (by omega : i ≠ 179)]
  · intro i hi hn
    rw [hFinal.registers i hi hn]
    have hi232 : i ≠ 232 := by
      simp only [registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      omega
    simp [scanReady,Function.update_of_ne hi232]
  · have hSupport := supportVertices_length s.memory inputBase 0 count
    have hCoefficient : ([] : List WordVertex).length+2*(supportVertices s.memory inputBase 0 count).length-
        (target s.memory inputBase 0 count []).length ≤ 2*count := by simp only [List.length_nil]; omega
    have hProduct := Nat.mul_le_mul_right (NLAHullInsertLoopMachine.unitCost count) hCoefficient
    have hBudget : 6+t ≤ 15*count+7+2*count*NLAHullInsertLoopMachine.unitCost count := by omega
    unfold NLAHullInsertLoopMachine.unitCost at hBudget
    nlinarith only [hBudget,Nat.zero_le (Nat.clog 2 (count+1))]

theorem scanProgram_in_caller (before after : Program) (stop : Instruction)
    (inputBase stackBase count : ℕ)
    (s : MachineState) (hpc : s.pc = before.length) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = count)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase) :
    ∃ steps final, execute (embedProgram before scanProgram after stop) steps s = some final ∧
      (embedProgram before scanProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+163 ∧ final.indices 173 = count ∧
      final.indices 170 = (target s.memory inputBase 0 count []).length ∧
      StackRep final.memory stackBase (target s.memory inputBase 0 count []) ∧
      StackFrame stackBase count s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(count+1)*(Nat.clog 2 (count+1)+1) := by
  obtain ⟨t,final,hRun,hHalt,hPc,hPosition,hLength,hRep,hMem,hIx,hReg,ht⟩ :=
    scanProgram_correct inputBase stackBase count {s with pc := 0} rfl hInputBase hStackBase hCount hDisjoint
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before scanProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before scanProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hPosition,hLength,hRep,?_,?_,?_ ,ht⟩
  · intro address hAddress
    exact hMem address hAddress
  · intro i hi hn
    exact hIx i hi hn
  · intro i hi hn
    exact hReg i hi hn

end NLAHullCoefficientScanLoop

end
