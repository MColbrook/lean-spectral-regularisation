module

public import SpectralRegularisation

@[expose] public section

/-! Actual rational external sampling nodes. Every complex word 4+j/count+0i
is stored by charged indexToReal, field division, and write instructions. No point table or field-to-index conversion oracle. -/
noncomputable section
namespace NLAScalarCauchyExternalNodeTable
open DeterministicSpectralRegularisation

def nodeProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexAdd 3 16 1 3,
  .literal 1 0 4,.literal 3 4 5,.indexToReal 2 0 6,
  .indexBranchLT 1 0 7 15,.indexToReal 0 1 8,.div 0 0 2 9,
  .add 0 3 0 10,.write 3 0 11,.indexAdd 3 3 2 12,
  .write 3 1 13,.indexAdd 3 3 2 14,.indexAdd 1 1 2 6,.halt]

theorem nodeProgram_length : nodeProgram.length=16 := rfl

def nodeWord (count q : ℕ) : ℝ := if q%2=0 then 4+(q/2:ℕ)/(count:ℝ) else 0

theorem nodeWord_even (count j : ℕ) : nodeWord count (2*j)=4+(j:ℝ)/(count:ℝ) := by simp [nodeWord]

theorem nodeWord_odd (count j : ℕ) : nodeWord count (2*j+1)=0 := by simp [nodeWord,Nat.add_mod]

def writtenPair (s : MachineState) : MachineState :=
  {s with
    pc:=14
    indices:=Function.update s.indices 3 (s.indices 3+2)
    registers:=Function.update s.registers 0 (4+(s.indices 1:ℝ)/s.registers 2)
    memory:=Function.update (Function.update s.memory (s.indices 3) (4+(s.indices 1:ℝ)/s.registers 2))
      (s.indices 3+1) 0}

theorem writtenPair_execute (s : MachineState) (hpc : s.pc=7)
    (hOne : s.indices 2=1) (hZero : s.registers 1=0) (hFour : s.registers 3=4)
    (hDen : s.registers 2≠0) : execute nodeProgram 7 s=some (writtenPair s) := by
  simp [execute,step,nodeProgram,hpc,hOne,hZero,hFour,hDen,writtenPair]

structure NodeData (initial : MachineState) (base count j : ℕ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) (registers : ℕ → ℝ) : Prop where
  pointer : indices 3=base+2*j
  words : memory=memoryBlockWrite initial.memory base (2*j) (nodeWord count)
  indicesFrame : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → indices i = initial.indices i
  registersFrame : ∀ i, 4 ≤ i → registers i = initial.registers i
  zero : registers 1=0
  denominator : registers 2=(count:ℝ)
  four : registers 3=4

abbrev NodeInv (initial : MachineState) (base count j : ℕ) (s : MachineState) : Prop :=
  NodeData initial base count j s.memory s.indices s.registers

theorem nodeInvariant_next (initial s : MachineState) (base count j : ℕ)
    (h : NodeInv initial base count j s) (hCounter : s.indices 1=j) :
    NodeInv initial base count (j+1) (countedLoopBump (writtenPair s) 1 2 6) := by
  constructor
  · change Function.update (Function.update s.indices 3 (s.indices 3+2)) 1
      ((writtenPair s).indices 1 + (writtenPair s).indices 2) 3 = _
    simp only [Function.update_of_ne (by decide : 3≠1),Function.update_self]
    rw [h.pointer]
    omega
  · change Function.update (Function.update s.memory (s.indices 3) (4+(s.indices 1:ℝ)/s.registers 2))
      (s.indices 3+1) 0=_
    rw [h.pointer,hCounter,h.denominator,h.words]
    have hCount : 2*(j+1)=(2*j+1)+1 := by omega
    rw [hCount,memoryBlockWrite_succ,memoryBlockWrite_succ,nodeWord_even,nodeWord_odd]
    congr 1
  · intro i hi1 hi2 hi3
    change Function.update (writtenPair s).indices 1 _ i=_
    rw [Function.update_of_ne hi1]
    change Function.update s.indices 3 _ i=_
    rw [Function.update_of_ne hi3]
    exact h.indicesFrame i hi1 hi2 hi3
  · intro i hi
    change Function.update s.registers 0 _ i=_
    rw [Function.update_of_ne (by omega : i≠0)]
    exact h.registersFrame i hi
  · simpa [writtenPair,countedLoopBump] using h.zero
  · simpa [writtenPair,countedLoopBump] using h.denominator
  · simpa [writtenPair,countedLoopBump] using h.four

theorem node_loop (initial s : MachineState) (base count : ℕ)
    (hpc : s.pc=6) (hCounter : s.indices 1=0) (hCount : s.indices 0=count)
    (hOne : s.indices 2=1) (hInv : NodeInv initial base count 0 s) :
    ∃ ticks final,execute nodeProgram ticks s=some final ∧ final.pc=15 ∧
      NodeInv initial base count count final ∧ ticks≤9*count+1 := by
  have hBody : ∀ (j : ℕ) (state : MachineState),j<count → state.pc=6 →
      state.indices 1=j → state.indices 0=count → state.indices 2=1 →
      NodeInv initial base count j state →
      ∃ (ticks : ℕ) (next : MachineState),execute nodeProgram ticks {state with pc:=7}=some next ∧
        ticks≤7 ∧ nodeProgram[next.pc]?=some (.indexAdd 1 1 2 6) ∧
        next.indices 1=j ∧ next.indices 0=count ∧ next.indices 2=1 ∧
        NodeInv initial base count (j+1) (countedLoopBump next 1 2 6) := by
    intro j state hj hp hc hn ho h
    have hDen : state.registers 2≠0 := by
      rw [h.denominator]
      exact_mod_cast (show count≠0 by omega)
    refine ⟨7,writtenPair {state with pc:=7},writtenPair_execute _ rfl ho h.zero h.four hDen,
      by omega,rfl,?_,?_,?_,nodeInvariant_next initial {state with pc:=7} base count j h hc⟩
    · simpa [writtenPair] using hc
    · simpa [writtenPair] using hn
    · simpa [writtenPair] using ho
  obtain ⟨ticks,final,he,hp,hc,hn,ho,hi,ht⟩ := countedLoop_execution_at nodeProgram
    1 0 2 6 7 15 count 7 (by omega) (by omega) rfl (NodeInv initial base count) hBody
    count 0 s (by omega) hpc hCounter hCount hOne hInv
  exact ⟨ticks,final,he,hp,hi,by omega⟩

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 (s.indices 16)
    registers := Function.update (Function.update (Function.update s.registers 1 0) 3 4) 2 (s.indices 0:ℝ)}

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute nodeProgram 6 s=some (ready s) := by
  simp [execute,step,nodeProgram,hpc,ready]

theorem ready_invariant (s : MachineState) (base count : ℕ) (hBase : s.indices 16 = base) (hCount : s.indices 0=count) :
    NodeInv s base count 0 (ready s) := by
  constructor
  · simp [ready,hBase]
  · simp [ready,memoryBlockWrite_zero]
  · intro i hi1 hi2 hi3
    simp only [ready,Function.update_of_ne hi1,Function.update_of_ne hi2,
      Function.update_of_ne hi3]
  · intro i hi
    simp only [ready,Function.update_of_ne (by omega : i ≠ 1),Function.update_of_ne (by omega : i≠2),Function.update_of_ne (by omega : i≠3)]
  · simp [ready]
  · simp [ready,hCount]
  · simp [ready]

/-- All ordinary sample words, the complete charged trace and exact frames.
There is no coefficient/point oracle and no initial scratch-register promise. -/
theorem nodeProgram_correct (count base : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count) (hBase : s.indices 16 = base) :
    ∃ ticks final, execute nodeProgram ticks s = some final ∧
      Halted nodeProgram final ∧ final.pc = 15 ∧
      (∀ j < count, final.memory (base+2*j) = 4+(j:ℝ)/(count:ℝ) ∧
        final.memory (base+2*j+1) = 0) ∧
      (∀ k, k < base ∨ base+2*count ≤ k → final.memory k = s.memory k) ∧
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) ∧ ticks ≤ 9*count+7 := by
  obtain ⟨ticks,final,he,hp,hi,ht⟩ := node_loop s (ready s) base count rfl
    (by simp [ready]) (by simpa [ready] using hCount) (by simp [ready])
    (ready_invariant s base count hBase hCount)
  have hex : execute nodeProgram (6+ticks) s = some final := by
    rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  refine ⟨6+ticks,final,hex,?_,hp,?_,?_,hi.indicesFrame,hi.registersFrame,by omega⟩
  · simp only [Halted,hp,nodeProgram,List.getElem?_cons_succ,List.getElem?_cons_zero]
  · intro j hj
    rw [hi.words]
    constructor
    · simpa only [nodeWord_even] using memoryBlockWrite_inside s.memory base
        (2*count) (nodeWord count) (2*j) (by omega)
    · have h := memoryBlockWrite_inside s.memory base (2*count) (nodeWord count) (2*j+1) (by omega)
      simpa only [nodeWord_odd,Nat.add_assoc] using h
  · intro k hk
    rw [hi.words]
    exact memoryBlockWrite_outside s.memory base (2*count) (nodeWord count) k hk

/-- The same charged leaf embedded in any caller. The replacement stop is
fetched at the returned pc and has not been executed. -/
theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = count) (hBase : s.indices 16 = base) :
    ∃ ticks final,
      execute (embedProgram before nodeProgram after stop) ticks s = some final ∧
      (embedProgram before nodeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+15 ∧
      (∀ j < count, final.memory (base+2*j) = 4+(j:ℝ)/(count:ℝ) ∧
        final.memory (base+2*j+1) = 0) ∧
      (∀ k, k < base ∨ base+2*count ≤ k → final.memory k = s.memory k) ∧
      (∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) ∧ ticks ≤ 9*count+7 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,final,he,hh,hp,hWords,hOutside,hIndices,hReals,ht⟩ :=
    nodeProgram_correct count base initial rfl hCount hBase
  have hstart : relocateState before.length initial = s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length final,?_,?_,?_,hWords,hOutside,hIndices,hReals,ht⟩
  · simpa only [hstart] using embedProgram_execute before nodeProgram after stop ticks initial final he
  · exact embedProgram_halt_target before nodeProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAScalarCauchyExternalNodeTable
