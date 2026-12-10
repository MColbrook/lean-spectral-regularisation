module

public import SpectralRegularisation.Implementation.HullRadiusArrayLoopWork
public import SpectralRegularisation.Implementation.HullEdgeRadiusCostWork

@[expose] public section

noncomputable section
namespace NLAHullRadiusArrayCost

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullRadiusArrayLoop

def logWork (c : ArrayInputs) : ℕ := Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1

def edgeCount : List WordVertex → ℕ
  | [] => 0
  | [_] => 0
  | _ :: a :: rest => 1+edgeCount (a :: rest)

def widthSum : List WordVertex → ℕ
  | [] => 0
  | [_] => 0
  | b :: a :: rest => b.1-a.1+widthSum (a :: rest)

theorem edgeCount_le_head (c : ArrayInputs) (a : WordVertex) (rest : List WordVertex)
    (hValid : Valid c (a :: rest)) : edgeCount (a :: rest) ≤ a.1 := by
  induction rest generalizing a with
  | nil => simp [edgeCount]
  | cons b rest ih =>
    have hOrder := hValid.2.2.1
    have hTail := ih b hValid.2.2.2.2
    simp only [edgeCount]
    omega

theorem widthSum_le_head (c : ArrayInputs) (a : WordVertex) (rest : List WordVertex)
    (hValid : Valid c (a :: rest)) : widthSum (a :: rest) ≤ a.1 := by
  induction rest generalizing a with
  | nil => simp [widthSum]
  | cons b rest ih =>
    have hOrder := hValid.2.2.1
    have hTail := ih b hValid.2.2.2.2
    simp only [widthSum]
    omega

theorem edgeCount_le_dimension (c : ArrayInputs) (stack : List WordVertex) (hValid : Valid c stack) :
    edgeCount stack ≤ c.m := by
  cases stack with
  | nil => simp [edgeCount]
  | cons a rest => exact (edgeCount_le_head c a rest hValid).trans (valid_head c a rest hValid).2

theorem widthSum_le_dimension (c : ArrayInputs) (stack : List WordVertex) (hValid : Valid c stack) :
    widthSum stack ≤ c.m := by
  cases stack with
  | nil => simp [widthSum]
  | cons a rest => exact (widthSum_le_head c a rest hValid).trans (valid_head c a rest hValid).2

/-- Every scalar call is charged once per actual edge. All individual block
    writes telescope through widthSum rather than being charged m per edge. -/
theorem workCost_edge_bound (c : ArrayInputs) (hm : 2 ≤ c.m) (hNUpper : c.N < 2^39*c.m^3)
    (stack : List WordVertex) : Valid c stack →
    workCost c stack ≤ edgeCount stack*(27000*(logWork c)^2+10)+6*widthSum stack+1 := by
  induction stack with
  | nil => intro hValid; simp [workCost,edgeCount,widthSum]
  | cons b tail ih =>
    cases tail with
    | nil => intro hValid; simp [workCost,edgeCount,widthSum]
    | cons a rest =>
      intro hValid
      obtain ⟨hb,hbBound,hab,hCap,hValidTail⟩ := hValid
      have haBound := (valid_head c a rest hValidTail).2
      have hEdge := NLAHullEdgeRadiusCost.edge_cost_log_bound a.1 b.1 c.N c.m c.B haBound hbBound hm hNUpper
      have hTail := ih hValidTail
      simp only [workCost,edgeCount,widthSum,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      dsimp [logWork] at hTail ⊢
      simp only [Nat.mul_add] at hTail
      omega

theorem workCost_source_bound (c : ArrayInputs) (hm : 2 ≤ c.m) (hNUpper : c.N < 2^39*c.m^3)
    (stack : List WordVertex) (hValid : Valid c stack) :
    workCost c stack+3 ≤ 28000*c.m*(logWork c)^2 := by
  have hWork := workCost_edge_bound c hm hNUpper stack hValid
  have hEdges := edgeCount_le_dimension c stack hValid
  have hWidths := widthSum_le_dimension c stack hValid
  have hEdgesScaled := Nat.mul_le_mul_right (27000*(logWork c)^2+10) hEdges
  have hWidthsScaled := Nat.mul_le_mul_left 6 hWidths
  have hLog : 1 ≤ logWork c := by dsimp [logWork]; omega
  have hLogSquared : 1 ≤ (logWork c)^2 := by nlinarith
  have hDimensionScaled : c.m ≤ c.m*(logWork c)^2 := by
    simpa using Nat.mul_le_mul_left c.m hLogSquared
  nlinarith

theorem arrayProgram_polylog (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 0 < c.N)
    (hNUpper : c.N < 2^39*c.m^3) (stack : List WordVertex)
    (hValid : Valid c stack) (hLayout : HullLayout c stack.length)
    (initial : MachineState) (hpc : initial.pc = 0) (hCount : initial.indices 170 = stack.length)
    (hStack : initial.indices 171 = c.stackBase) (hExponent : initial.indices 190 = c.N)
    (hM : initial.indices 195 = c.m) (hWork : initial.indices 196 = c.workBase)
    (hB : initial.indices 197 = c.B) (hLeft : initial.indices 198 = c.leftBase)
    (hRight : initial.indices 199 = c.rightBase) (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final, execute NLAHullRadiusArrayControl.arrayProgram steps initial = some final ∧
      Halted NLAHullRadiusArrayControl.arrayProgram final ∧ final.pc = 263 ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 28000*c.m*(Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1)^2 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hFinalCount,hTwo,hMetadata,hMemory,hFrame,hIndices,hRegisters,hClock⟩ :=
    arrayProgram_correct c hm hN stack hValid hLayout initial hpc hCount hStack hExponent
      hM hWork hB hLeft hRight hRep
  exact ⟨t,final,hRun,hHalt,hPc,hMemory,hFrame,hIndices,hRegisters,
    hClock.trans (workCost_source_bound c hm hNUpper stack hValid)⟩

theorem arrayProgram_polylog_in_caller (before after : Program) (stop : Instruction)
    (c : ArrayInputs) (hm : 2 ≤ c.m) (hN : 0 < c.N) (hNUpper : c.N < 2^39*c.m^3)
    (stack : List WordVertex) (hValid : Valid c stack) (hLayout : HullLayout c stack.length)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCount : initial.indices 170 = stack.length)
    (hStack : initial.indices 171 = c.stackBase) (hExponent : initial.indices 190 = c.N)
    (hM : initial.indices 195 = c.m) (hWork : initial.indices 196 = c.workBase)
    (hB : initial.indices 197 = c.B) (hLeft : initial.indices 198 = c.leftBase)
    (hRight : initial.indices 199 = c.rightBase) (hRep : StackRep initial.memory c.stackBase stack) :
    ∃ steps final,
      execute (embedProgram before NLAHullRadiusArrayControl.arrayProgram after stop) steps initial = some final ∧
      (embedProgram before NLAHullRadiusArrayControl.arrayProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+263 ∧
      (∀ address, OutsideWork c address → final.memory address = filledHull initial.memory c stack address) ∧
      (∀ address, OutsideWork c address → (address < c.leftBase ∨ c.leftBase+c.m ≤ address) →
        (address < c.rightBase ∨ c.rightBase+c.m ≤ address) → final.memory address = initial.memory address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 28000*c.m*(Nat.clog 2 c.m+Nat.clog 2 (c.B+2)+1)^2 := by
  obtain ⟨t,final,hRun,hStop,hPc,hFinalCount,hTwo,hMetadata,hMemory,hFrame,hIndices,hRegisters,hClock⟩ :=
    arrayProgram_in_caller before after stop c hm hN stack hValid hLayout initial hpc hCount hStack hExponent
      hM hWork hB hLeft hRight hRep
  exact ⟨t,final,hRun,hStop,hPc,hMemory,hFrame,hIndices,hRegisters,
    hClock.trans (workCost_source_bound c hm hNUpper stack hValid)⟩

end NLAHullRadiusArrayCost
end
