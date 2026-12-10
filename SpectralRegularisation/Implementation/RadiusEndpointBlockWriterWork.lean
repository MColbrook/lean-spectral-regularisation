module

public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLARadiusEndpointBlockWriter

open DeterministicSpectralRegularisation

def pairWrite (memory : ℕ → ℝ) (leftBase rightBase position : ℕ) (l u : ℝ) : ℕ → ℝ :=
  Function.update (Function.update memory (leftBase+position) l) (rightBase+position) u

def fillPairs (memory : ℕ → ℝ) (leftBase rightBase : ℕ) : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ
  | _,0,_,_ => memory
  | start,count+1,l,u => fillPairs (pairWrite memory leftBase rightBase start l u) leftBase rightBase (start+1) count l u

theorem fillPairs_frame (memory : ℕ → ℝ) (leftBase rightBase start count : ℕ) (l u : ℝ)
    (address : ℕ)
    (hLeft : address < leftBase+start ∨ leftBase+start+count ≤ address)
    (hRight : address < rightBase+start ∨ rightBase+start+count ≤ address) :
    fillPairs memory leftBase rightBase start count l u address = memory address := by
  induction count generalizing memory start with
  | zero => rfl
  | succ count ih =>
    rw [fillPairs,ih (pairWrite memory leftBase rightBase start l u) (start+1) (by omega) (by omega)]
    simp [pairWrite,Function.update_of_ne (by omega : address ≠ leftBase+start),
      Function.update_of_ne (by omega : address ≠ rightBase+start)]

/-- The two output intervals are disjoint; no simultaneous-memory-write or
    prefilled endpoint array is assumed. -/
theorem fillPairs_values (memory : ℕ → ℝ) (leftBase rightBase start count : ℕ) (l u : ℝ)
    (hDisjoint : leftBase+start+count ≤ rightBase+start ∨ rightBase+start+count ≤ leftBase+start) :
    ∀ k < count,
      fillPairs memory leftBase rightBase start count l u (leftBase+start+k) = l ∧
      fillPairs memory leftBase rightBase start count l u (rightBase+start+k) = u := by
  induction count generalizing memory start with
  | zero => intro k hk; omega
  | succ count ih =>
    intro k hk
    cases k with
    | zero =>
      have hLeftFrame := fillPairs_frame (pairWrite memory leftBase rightBase start l u)
        leftBase rightBase (start+1) count l u (leftBase+start) (Or.inl (by omega)) (by omega)
      have hRightFrame := fillPairs_frame (pairWrite memory leftBase rightBase start l u)
        leftBase rightBase (start+1) count l u (rightBase+start) (by omega) (Or.inl (by omega))
      have hNe : leftBase+start ≠ rightBase+start := by omega
      simp only [Nat.add_zero,fillPairs]
      rw [hLeftFrame,hRightFrame]
      constructor
      · change Function.update (Function.update memory (leftBase+start) l) (rightBase+start) u (leftBase+start) = l
        rw [Function.update_of_ne hNe,Function.update_self]
      · simp [pairWrite]
    | succ k =>
      have hTail := ih (pairWrite memory leftBase rightBase start l u) (start+1) (by omega) k (by omega)
      change fillPairs (pairWrite memory leftBase rightBase start l u) leftBase rightBase (start+1) count l u
          (leftBase+start+(k+1)) = l ∧
        fillPairs (pairWrite memory leftBase rightBase start l u) leftBase rightBase (start+1) count l u
          (rightBase+start+(k+1)) = u
      rw [show leftBase+start+(k+1) = leftBase+(start+1)+k by omega,
        show rightBase+start+(k+1) = rightBase+(start+1)+k by omega]
      exact hTail

/-- Input160/161 are the half-open root-index range;198/199 are the output
    bases and13/14 are the already computed enclosure endpoints. -/
def writerProgram : Program := [
  .indexLiteral 192 0 1,.indexLiteral 194 1 2,.indexAdd 193 160 192 3,
  .indexBranchLT 193 161 4 9,
  .indexAdd 201 198 193 5,.write 201 13 6,
  .indexAdd 202 199 193 7,.write 202 14 8,
  .indexAdd 193 193 194 3,.halt]

theorem writerProgram_length : writerProgram.length = 10 := by decide

def writerReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 192 0
  let ix := Function.update ix 194 1
  {s with pc := 3,indices := Function.update ix 193 (s.indices 160)}

theorem writerReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute writerProgram 3 s = some (writerReady s) := by
  simp [execute,step,writerProgram,hpc,writerReady]

theorem writerGuard_execute (s : MachineState) (hpc : s.pc = 3) :
    execute writerProgram 1 s = some {s with pc := if s.indices 193 < s.indices 161 then 4 else 9} := by
  simp [execute,step,writerProgram,hpc]

def writtenState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 201 (s.indices 198+s.indices 193)
  let ix := Function.update ix 202 (s.indices 199+s.indices 193)
  {s with
    pc := 3
    indices := Function.update ix 193 (s.indices 193+1)
    memory := pairWrite s.memory (s.indices 198) (s.indices 199) (s.indices 193) (s.registers 13) (s.registers 14)}

theorem writtenState_execute (s : MachineState) (hpc : s.pc = 4) (hOne : s.indices 194 = 1) :
    execute writerProgram 5 s = some (writtenState s) := by
  simp [execute,step,writerProgram,hpc,hOne,writtenState,pairWrite]

theorem writerLoop_correct (start count finish leftBase rightBase : ℕ) (hFinish : start+count = finish) :
    ∀ (s : MachineState), s.pc = 3 → s.indices 193 = start → s.indices 161 = finish →
      s.indices 198 = leftBase → s.indices 199 = rightBase → s.indices 194 = 1 →
      ∃ final, execute writerProgram (6*count+1) s = some final ∧ Halted writerProgram final ∧
        final.pc = 9 ∧ final.indices 193 = finish ∧
        final.memory = fillPairs s.memory leftBase rightBase start count (s.registers 13) (s.registers 14) ∧
        final.registers = s.registers ∧
        (∀ i, i ≠ 193 → i ≠ 201 → i ≠ 202 → final.indices i = s.indices i) := by
  induction count generalizing start with
  | zero =>
    intro s hpc hStart hEnd hLeft hRight hOne
    have hSame : start = finish := by omega
    let final : MachineState := {s with pc := 9}
    have hGuard : execute writerProgram 1 s = some final := by
      simpa [hStart,hEnd,hSame,final] using writerGuard_execute s hpc
    refine ⟨final,hGuard,?_,rfl,hStart.trans hSame,rfl,rfl,?_⟩
    · simp [Halted,writerProgram,final]
    · intro i h193 h201 h202; rfl
  | succ count ih =>
    intro s hpc hStart hEnd hLeft hRight hOne
    have hLess : start < finish := by omega
    let entered : MachineState := {s with pc := 4}
    have hGuard : execute writerProgram 1 s = some entered := by
      simpa [hStart,hEnd,hLess,entered] using writerGuard_execute s hpc
    have hBody := writtenState_execute entered rfl hOne
    let middle := writtenState entered
    have hMiddleStart : middle.indices 193 = start+1 := by simp [middle,writtenState,entered,hStart]
    obtain ⟨final,hTail,hHalt,hPc,hFinalCursor,hMemory,hRegisters,hIndices⟩ :=
      ih (start+1) (by omega) middle rfl hMiddleStart
        (by simpa [middle,writtenState,entered] using hEnd)
        (by simpa [middle,writtenState,entered] using hLeft)
        (by simpa [middle,writtenState,entered] using hRight)
        (by simpa [middle,writtenState,entered] using hOne)
    have hTrace : execute writerProgram (6*(count+1)+1) s = some final := by
      rw [show 6*(count+1)+1 = 1+5+(6*count+1) by omega,execute_add,execute_add,
        hGuard,Option.bind_some,hBody,Option.bind_some]
      exact hTail
    have hMiddleMemory : middle.memory = pairWrite s.memory leftBase rightBase start (s.registers 13) (s.registers 14) := by
      simp [middle,writtenState,entered,hStart,hLeft,hRight]
    refine ⟨final,hTrace,hHalt,hPc,hFinalCursor,?_,hRegisters,?_⟩
    · change final.memory = fillPairs middle.memory leftBase rightBase (start+1) count (s.registers 13) (s.registers 14) at hMemory
      rw [hMiddleMemory] at hMemory
      exact hMemory
    · intro i hi193 hi201 hi202
      rw [hIndices i hi193 hi201 hi202]
      simp [middle,writtenState,entered,Function.update_of_ne hi193,
        Function.update_of_ne hi201,Function.update_of_ne hi202]

theorem writerProgram_correct (start finish leftBase rightBase : ℕ) (hOrder : start ≤ finish)
    (s : MachineState) (hpc : s.pc = 0) (hStart : s.indices 160 = start) (hEnd : s.indices 161 = finish)
    (hLeft : s.indices 198 = leftBase) (hRight : s.indices 199 = rightBase) :
    ∃ final, execute writerProgram (6*(finish-start)+4) s = some final ∧ Halted writerProgram final ∧
      final.pc = 9 ∧ final.indices 193 = finish ∧ final.indices 192 = 0 ∧ final.indices 194 = 1 ∧
      final.memory = fillPairs s.memory leftBase rightBase start (finish-start) (s.registers 13) (s.registers 14) ∧
      final.registers = s.registers ∧
      (∀ i, i ≠ 192 → i ≠ 193 → i ≠ 194 → i ≠ 201 → i ≠ 202 → final.indices i = s.indices i) := by
  obtain ⟨final,hLoop,hHalt,hPc,hFinalCursor,hMemory,hRegisters,hIndices⟩ :=
    writerLoop_correct start (finish-start) finish leftBase rightBase (by omega) (writerReady s) rfl
      (by simp [writerReady,hStart]) (by simpa [writerReady] using hEnd)
      (by simpa [writerReady] using hLeft) (by simpa [writerReady] using hRight) (by simp [writerReady])
  have hTrace : execute writerProgram (6*(finish-start)+4) s = some final := by
    rw [show 6*(finish-start)+4 = 3+(6*(finish-start)+1) by omega,execute_add,
      writerReady_execute s hpc,Option.bind_some]
    exact hLoop
  refine ⟨final,hTrace,hHalt,hPc,hFinalCursor,?_,?_,hMemory,hRegisters,?_⟩
  · simpa [writerReady] using hIndices 192 (by decide) (by decide) (by decide)
  · simpa [writerReady] using hIndices 194 (by decide) (by decide) (by decide)
  · intro i hi192 hi193 hi194 hi201 hi202
    rw [hIndices i hi193 hi201 hi202]
    simp [writerReady,Function.update_of_ne hi192,Function.update_of_ne hi193,Function.update_of_ne hi194]

/-- Exact endpoint words and complete memory framing of the ordinary writer. -/
theorem writerProgram_values (start finish leftBase rightBase : ℕ) (hOrder : start ≤ finish)
    (hDisjoint : leftBase+finish ≤ rightBase+start ∨ rightBase+finish ≤ leftBase+start)
    (s : MachineState) (hpc : s.pc = 0) (hStart : s.indices 160 = start) (hEnd : s.indices 161 = finish)
    (hLeft : s.indices 198 = leftBase) (hRight : s.indices 199 = rightBase) :
    ∃ final, execute writerProgram (6*(finish-start)+4) s = some final ∧ Halted writerProgram final ∧
      (∀ k < finish-start, final.memory (leftBase+start+k) = s.registers 13 ∧
        final.memory (rightBase+start+k) = s.registers 14) ∧
      (∀ address, (address < leftBase+start ∨ leftBase+finish ≤ address) →
        (address < rightBase+start ∨ rightBase+finish ≤ address) → final.memory address = s.memory address) ∧
      final.registers = s.registers := by
  obtain ⟨final,hRun,hHalt,hPc,hCursor,hZero,hOne,hMemory,hRegisters,hIndices⟩ :=
    writerProgram_correct start finish leftBase rightBase hOrder s hpc hStart hEnd hLeft hRight
  refine ⟨final,hRun,hHalt,?_,?_,hRegisters⟩
  · rw [hMemory]
    exact fillPairs_values s.memory leftBase rightBase start (finish-start) (s.registers 13) (s.registers 14) (by omega)
  · intro address hL hR
    rw [hMemory]
    exact fillPairs_frame s.memory leftBase rightBase start (finish-start) (s.registers 13) (s.registers 14)
      address (by omega) (by omega)

theorem writerProgram_in_caller (before after : Program) (stop : Instruction)
    (start finish leftBase rightBase : ℕ) (hOrder : start ≤ finish)
    (s : MachineState) (hpc : s.pc = before.length) (hStart : s.indices 160 = start)
    (hEnd : s.indices 161 = finish) (hLeft : s.indices 198 = leftBase) (hRight : s.indices 199 = rightBase) :
    ∃ final, execute (embedProgram before writerProgram after stop) (6*(finish-start)+4) s = some final ∧
      (embedProgram before writerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+9 ∧ final.indices 193 = finish ∧ final.indices 192 = 0 ∧ final.indices 194 = 1 ∧
      final.memory = fillPairs s.memory leftBase rightBase start (finish-start) (s.registers 13) (s.registers 14) ∧
      final.registers = s.registers ∧
      (∀ i, i ≠ 192 → i ≠ 193 → i ≠ 194 → i ≠ 201 → i ≠ 202 → final.indices i = s.indices i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCursor,hZero,hOne,hMemory,hRegisters,hIndices⟩ :=
    writerProgram_correct start finish leftBase rightBase hOrder {s with pc := 0} rfl hStart hEnd hLeft hRight
  have hStartState : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before writerProgram after stop (6*(finish-start)+4) {s with pc := 0} final hRun
  rw [hStartState] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before writerProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCursor,hZero,hOne,hMemory,hRegisters,hIndices⟩

end NLARadiusEndpointBlockWriter

end
