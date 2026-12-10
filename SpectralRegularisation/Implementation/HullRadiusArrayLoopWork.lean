module

public import SpectralRegularisation.Implementation.HullRadiusArrayRoundWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAHullRadiusArrayLoop

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullEdgeRadiusMachine
open NLAHullRadiusArrayControl NLAHullRadiusArrayRound NLARadiusEndpointBlockWriter
open NLARootRadiusEndpoints NLARootRadiusCost

structure ArrayInputs where
  stackBase : ℕ
  N : ℕ
  m : ℕ
  B : ℕ
  workBase : ℕ
  leftBase : ℕ
  rightBase : ℕ

def OutsideWork (c : ArrayInputs) (address : ℕ) : Prop :=
  address < c.workBase ∨ c.workBase+(Nat.clog 2 (c.B+9)+1) ≤ address

def Separate (base length base' length' : ℕ) : Prop :=
  base+length ≤ base' ∨ base'+length' ≤ base

/-- These numerical address separations preserve all unprocessed hull words.
    Output/work mutual separation is an additional requirement for reading
    both final arrays; it is not silently inferred from this hull frame. -/
def HullLayout (c : ArrayInputs) (count : ℕ) : Prop :=
  Separate c.workBase (Nat.clog 2 (c.B+9)+1) c.stackBase (2*count) ∧
  Separate c.leftBase c.m c.stackBase (2*count) ∧
  Separate c.rightBase c.m c.stackBase (2*count)

def Valid (c : ArrayInputs) : List WordVertex → Prop
  | [] => True
  | [a] => 0 < a.2 ∧ a.1 ≤ c.m
  | b :: a :: rest => 0 < b.2 ∧ b.1 ≤ c.m ∧ a.1 < b.1 ∧ estimate a b c.N ≤ 64 ∧ Valid c (a :: rest)

def filledHull (memory : ℕ → ℝ) (c : ArrayInputs) : List WordVertex → ℕ → ℝ
  | [] => memory
  | [_] => memory
  | b :: a :: rest => filledHull (fillPairs memory c.leftBase c.rightBase a.1 (b.1-a.1)
      (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2) c (a :: rest)

def workCost (c : ArrayInputs) : List WordVertex → ℕ
  | [] => 1
  | [_] => 1
  | b :: a :: rest =>
      11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+50+
        scalarCost (2*(b.1-a.1)*c.N) c.m c.B+6*(b.1-a.1)+workCost c (a :: rest)

structure LoopInputs (c : ArrayInputs) (stack : List WordVertex) (s : MachineState) : Prop where
  pc : s.pc = 3
  zero : s.indices 192 = 0
  two : s.indices 200 = 2
  count : s.indices 170 = stack.length
  stackBase : s.indices 171 = c.stackBase
  exponent : s.indices 190 = c.N
  dimension : s.indices 195 = c.m
  work : s.indices 196 = c.workBase
  precision : s.indices 197 = c.B
  leftBase : s.indices 198 = c.leftBase
  rightBase : s.indices 199 = c.rightBase
  representation : StackRep s.memory c.stackBase stack

theorem valid_head (c : ArrayInputs) (a : WordVertex) (rest : List WordVertex)
    (h : Valid c (a :: rest)) : 0 < a.2 ∧ a.1 ≤ c.m := by
  cases rest with
  | nil => exact h
  | cons b tail => exact ⟨h.1,h.2.1⟩

theorem hullLayout_shrink (c : ArrayInputs) (count count' : ℕ) (h : count' ≤ count)
    (hLayout : HullLayout c count) : HullLayout c count' := by
  unfold HullLayout at *
  rcases hLayout with ⟨hW,hL,hR⟩
  unfold Separate at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem filledHull_congr_on (memory memory' : ℕ → ℝ) (P : ℕ → Prop)
    (hMemory : ∀ address, P address → memory address = memory' address)
    (c : ArrayInputs) (stack : List WordVertex) :
    ∀ address, P address → filledHull memory c stack address = filledHull memory' c stack address := by
  induction stack generalizing memory memory' with
  | nil => exact hMemory
  | cons b tail ih =>
    cases tail with
    | nil => exact hMemory
    | cons a rest =>
      exact ih _ _ (fillPairs_congr_on memory memory' P hMemory c.leftBase c.rightBase a.1 (b.1-a.1)
        (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2)

/-- The actual child trace's exact restricted-memory result suffices to
    preserve the still-needed tail of the ordinary hull stack. -/
theorem tail_stack_preserved (c : ArrayInputs) (a b : WordVertex) (rest : List WordVertex)
    (initial final : MachineState) (hLayout : HullLayout c (b :: a :: rest).length)
    (hBound : b.1 ≤ c.m) (hOrder : a.1 < b.1)
    (hRep : StackRep initial.memory c.stackBase (b :: a :: rest))
    (hMemory : ∀ address, OutsideWork c address → final.memory address =
      fillPairs initial.memory c.leftBase c.rightBase a.1 (b.1-a.1)
        (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2 address) :
    StackRep final.memory c.stackBase (a :: rest) := by
  refine stackRep_congr initial.memory final.memory c.stackBase (a :: rest) hRep.1 ?_
  intro address hLow hHigh
  rcases hLayout with ⟨hW,hL,hR⟩
  have hOutside : OutsideWork c address := by
    unfold Separate at hW
    unfold OutsideWork
    simp only [List.length_cons] at *
    omega
  rw [hMemory address hOutside]
  apply fillPairs_frame
  · unfold Separate at hL
    simp only [List.length_cons] at *
    omega
  · unfold Separate at hR
    simp only [List.length_cons] at *
    omega

theorem short_spec (c : ArrayInputs) (stack : List WordVertex) (hShort : stack.length ≤ 1) :
    (∀ memory, filledHull memory c stack = memory) ∧ workCost c stack = 1 := by
  cases stack with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons b tail =>
    cases tail with
    | nil => exact ⟨fun _ => rfl,rfl⟩
    | cons a rest => simp only [List.length_cons] at hShort; omega

theorem arrayLoop_short (c : ArrayInputs) (stack : List WordVertex) (hShort : stack.length ≤ 1)
    (initial : MachineState) (hs : LoopInputs c stack initial) :
    ∃ steps final, execute arrayProgram steps initial = some final ∧ Halted arrayProgram final ∧
      final.pc = 263 ∧ final.indices 170 ≤ 1 ∧
      (∀ i ∈ metadataIndices, final.indices i = initial.indices i) ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ workCost c stack := by
  let final : MachineState := {initial with pc := 263}
  have hLess : initial.indices 170 < initial.indices 200 := by rw [hs.count,hs.two]; omega
  have hGuard : execute arrayProgram 1 initial = some final := by
    simpa [hLess,final] using guard_execute initial hs.pc
  obtain ⟨hFilled,hCost⟩ := short_spec c stack hShort
  refine ⟨1,final,hGuard,arrayProgram_halt final rfl,rfl,?_,?_,?_,?_,?_,by omega⟩
  · exact hs.count.le.trans hShort
  · intro i hi; rfl
  · intro address hOutside; change initial.memory address = _; rw [hFilled]
  · intro i hi; rfl
  · intro i hi; rfl

/-- Every iteration and recursive return of the fixed controller is discharged
    by induction on the actual stored hull. The list is a proof interpretation
    of ordinary memory, never an executable input or a supplied child trace. -/
theorem arrayLoop_correct (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 0 < c.N) (stack : List WordVertex) :
    Valid c stack → HullLayout c stack.length →
    ∀ initial, LoopInputs c stack initial →
    ∃ steps final, execute arrayProgram steps initial = some final ∧ Halted arrayProgram final ∧
      final.pc = 263 ∧ final.indices 170 ≤ 1 ∧
      (∀ i ∈ metadataIndices, final.indices i = initial.indices i) ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ workCost c stack := by
  induction stack with
  | nil =>
    intro hValid hLayout initial hs
    exact arrayLoop_short c [] (by simp) initial hs
  | cons b tail ih =>
    cases tail with
    | nil =>
      intro hValid hLayout initial hs
      exact arrayLoop_short c [b] (by simp) initial hs
    | cons a rest =>
      intro hValid hLayout initial hs
      obtain ⟨hb,hbBound,hab,hCap,hValidTail⟩ := hValid
      have ha := (valid_head c a rest hValidTail).1
      obtain ⟨tr,middle,hRound,hMiddlePc,hMiddleCount,hMiddleZero,hMiddleOne,
          hRoundMetadata,hRoundMemory,hRoundIndices,hRoundRegisters,hRoundClock⟩ :=
        arrayRound_correct a b rest c.stackBase c.N c.m c.B c.workBase c.leftBase c.rightBase
          ha hb hab hN hm hCap initial hs.pc hs.zero hs.two hs.count hs.stackBase hs.exponent
          hs.dimension hs.work hs.precision hs.leftBase hs.rightBase hs.representation
      have hMiddle : LoopInputs c (a :: rest) middle := {
        pc := hMiddlePc
        zero := hMiddleZero
        two := (hRoundMetadata 200 (by decide)).trans hs.two
        count := hMiddleCount
        stackBase := (hRoundMetadata 171 (by decide)).trans hs.stackBase
        exponent := (hRoundMetadata 190 (by decide)).trans hs.exponent
        dimension := (hRoundMetadata 195 (by decide)).trans hs.dimension
        work := (hRoundMetadata 196 (by decide)).trans hs.work
        precision := (hRoundMetadata 197 (by decide)).trans hs.precision
        leftBase := (hRoundMetadata 198 (by decide)).trans hs.leftBase
        rightBase := (hRoundMetadata 199 (by decide)).trans hs.rightBase
        representation := tail_stack_preserved c a b rest initial middle hLayout hbBound hab
          hs.representation hRoundMemory }
      have hLayoutTail : HullLayout c (a :: rest).length :=
        hullLayout_shrink c _ _ (by simp) hLayout
      obtain ⟨tt,final,hTail,hHalt,hPc,hCount,hMetadata,hMemory,hIndices,hRegisters,hClock⟩ :=
        ih hValidTail hLayoutTail middle hMiddle
      have hTrace : execute arrayProgram (tr+tt) initial = some final := by
        rw [execute_add,hRound,Option.bind_some]; exact hTail
      refine ⟨tr+tt,final,hTrace,hHalt,hPc,hCount,?_,?_,?_,?_,?_⟩
      · intro i hi; exact (hMetadata i hi).trans (hRoundMetadata i hi)
      · intro address hOutside
        rw [hMemory address hOutside]
        exact filledHull_congr_on middle.memory
          (fillPairs initial.memory c.leftBase c.rightBase a.1 (b.1-a.1)
            (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2)
          (OutsideWork c) hRoundMemory c (a :: rest) address hOutside
      · intro i hi; exact (hIndices i hi).trans (hRoundIndices i hi)
      · intro i hi; exact (hRegisters i hi).trans (hRoundRegisters i hi)
      · change tr+tt ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+50+
          scalarCost (2*(b.1-a.1)*c.N) c.m c.B+6*(b.1-a.1)+workCost c (a :: rest)
        omega

theorem filledHull_frame (c : ArrayInputs) (stack : List WordVertex) :
    Valid c stack → ∀ memory address,
      (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
      (address < c.rightBase ∨ c.rightBase+c.m ≤ address) →
      filledHull memory c stack address = memory address := by
  induction stack with
  | nil => intro hValid memory address hLeft hRight; rfl
  | cons b tail ih =>
    cases tail with
    | nil => intro hValid memory address hLeft hRight; rfl
    | cons a rest =>
      intro hValid memory address hLeft hRight
      obtain ⟨hb,hbBound,hab,hCap,hTail⟩ := hValid
      change filledHull (fillPairs memory c.leftBase c.rightBase a.1 (b.1-a.1)
        (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2)
        c (a :: rest) address = memory address
      rw [ih hTail _ address hLeft hRight]
      exact fillPairs_frame memory c.leftBase c.rightBase a.1 (b.1-a.1)
        (endpoints c.m c.B (estimate a b c.N)).1 (endpoints c.m c.B (estimate a b c.N)).2
        address (by omega) (by omega)

/-- One finite program from ordinary stored hull/configuration words. All
    iteration traces are derived; no endpoint array or hull-edge trace is input. -/
theorem arrayProgram_correct (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 0 < c.N)
    (stack : List WordVertex) (hValid : Valid c stack) (hLayout : HullLayout c stack.length)
    (initial : MachineState) (hpc : initial.pc = 0) (hCount : initial.indices 170 = stack.length)
    (hStack : initial.indices 171 = c.stackBase) (hExponent : initial.indices 190 = c.N)
    (hM : initial.indices 195 = c.m) (hWork : initial.indices 196 = c.workBase)
    (hB : initial.indices 197 = c.B) (hLeft : initial.indices 198 = c.leftBase)
    (hRight : initial.indices 199 = c.rightBase) (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final, execute arrayProgram steps initial = some final ∧ Halted arrayProgram final ∧
      final.pc = 263 ∧ final.indices 170 ≤ 1 ∧ final.indices 200 = 2 ∧
      (∀ i ∈ metadataIndices, i ≠ 200 → final.indices i = initial.indices i) ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ workCost c stack+3 := by
  let ready := readyState initial
  have hReady : LoopInputs c stack ready := {
    pc := rfl
    zero := by simp [ready,readyState]
    two := by simp [ready,readyState]
    count := by simpa [ready,readyState] using hCount
    stackBase := by simpa [ready,readyState] using hStack
    exponent := by simpa [ready,readyState] using hExponent
    dimension := by simpa [ready,readyState] using hM
    work := by simpa [ready,readyState] using hWork
    precision := by simpa [ready,readyState] using hB
    leftBase := by simpa [ready,readyState] using hLeft
    rightBase := by simpa [ready,readyState] using hRight
    representation := hRep }
  obtain ⟨t,final,hRun,hHalt,hPc,hFinalCount,hMetadata,hMemory,hIndices,hRegisters,hClock⟩ :=
    arrayLoop_correct c hm hN stack hValid hLayout ready hReady
  have hTrace : execute arrayProgram (3+t) initial = some final := by
    rw [execute_add,readyState_execute initial hpc,Option.bind_some]; exact hRun
  refine ⟨3+t,final,hTrace,hHalt,hPc,hFinalCount,?_,?_,hMemory,?_,?_,hRegisters,by omega⟩
  · simpa [ready,readyState] using hMetadata 200 (by decide)
  · intro i hi h200
    have h192 : i ≠ 192 := by simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have h194 : i ≠ 194 := by simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    rw [hMetadata i hi]
    simp [ready,readyState,Function.update_of_ne h192,Function.update_of_ne h194,Function.update_of_ne h200]
  · intro address hOutside hL hR
    rw [hMemory address hOutside]
    exact filledHull_frame c stack hValid initial.memory address hL hR
  · intro i hi
    rw [hIndices i hi]
    simp [ready,readyState,Function.update_of_ne (by omega : i ≠ 192),
      Function.update_of_ne (by omega : i ≠ 194),Function.update_of_ne (by omega : i ≠ 200)]

theorem arrayProgram_in_caller (before after : Program) (stop : Instruction)
    (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 0 < c.N)
    (stack : List WordVertex) (hValid : Valid c stack) (hLayout : HullLayout c stack.length)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCount : initial.indices 170 = stack.length)
    (hStack : initial.indices 171 = c.stackBase) (hExponent : initial.indices 190 = c.N)
    (hM : initial.indices 195 = c.m) (hWork : initial.indices 196 = c.workBase)
    (hB : initial.indices 197 = c.B) (hLeft : initial.indices 198 = c.leftBase)
    (hRight : initial.indices 199 = c.rightBase) (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final, execute (embedProgram before arrayProgram after stop) steps initial = some final ∧
      (embedProgram before arrayProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+263 ∧ final.indices 170 ≤ 1 ∧ final.indices 200 = 2 ∧
      (∀ i ∈ metadataIndices, i ≠ 200 → final.indices i = initial.indices i) ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ workCost c stack+3 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hFinalCount,hTwo,hMetadata,hMemory,hFrame,hIndices,hRegisters,hClock⟩ :=
    arrayProgram_correct c hm hN stack hValid hLayout {initial with pc := 0} rfl hCount hStack hExponent
      hM hWork hB hLeft hRight hRep
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before arrayProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before arrayProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hFinalCount,hTwo,hMetadata,hMemory,hFrame,hIndices,hRegisters,hClock⟩

end NLAHullRadiusArrayLoop
end
