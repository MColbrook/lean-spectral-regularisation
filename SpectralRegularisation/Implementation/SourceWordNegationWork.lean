module

public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency
public import SpectralRegularisation.Implementation.StructuredInverseRawInputWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceWordNegation
open DeterministicSpectralRegularisation

/-- Ordinary word negation. count0/source15/output17, with explicit fresh
output separation. No prepared zero array or vector-field instruction. -/
def negateProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexLiteral 6 0 3,
  .indexAdd 3 15 6 4,.indexAdd 5 17 6 5,.literal 0 0 6,
  .indexBranchLT 1 0 7 13,
  .read 1 3 8,.sub 2 0 1 9,.write 5 2 10,
  .indexAdd 3 3 2 11,.indexAdd 5 5 2 12,.indexAdd 1 1 2 6,.halt]

def bodyResult (s : MachineState) : MachineState := {s with
  pc:=12
  registers:=Function.update (Function.update s.registers 1 (s.memory (s.indices 3))) 2 (-s.memory (s.indices 3))
  indices:=Function.update (Function.update s.indices 3 (s.indices 3+1)) 5 (s.indices 5+1)
  memory:=Function.update s.memory (s.indices 5) (-s.memory (s.indices 3))}

def ready (s : MachineState) : MachineState := {s with
  pc:=6
  indices:=Function.update (Function.update (Function.update (Function.update
    (Function.update s.indices 1 0) 2 1) 6 0) 3 (s.indices 15)) 5 (s.indices 17)
  registers:=Function.update s.registers 0 0}

structure Invariant (count source output : ℕ) (original : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 0=count
  counter_eq : s.indices 1=j
  one : s.indices 2=1
  zero : s.registers 0=0
  source_pointer : s.indices 3=source+j
  output_pointer : s.indices 5=output+j
  memory_eq : s.memory=memoryBlockWrite original output j (fun i => -original (source+i))

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute negateProgram 6 s=some (ready s) := by
  simp [execute,step,negateProgram,hp,ready]

theorem body_execute (s : MachineState) (hp : s.pc=7) (hOne : s.indices 2=1) (hZero : s.registers 0=0) :
    execute negateProgram 5 s=some (bodyResult s) := by
  simp [execute,step,negateProgram,hp,hOne,hZero,bodyResult]

theorem body_invariant (count source output j : ℕ) (original : ℕ → ℝ) (hj : j<count)
    (s : MachineState) (h : Invariant count source output original j s)
    (hSeparate : output+count ≤ source ∨ source+count ≤ output) :
    Invariant count source output original (j+1) (countedLoopBump (bodyResult s) 1 2 6) := by
  have hRead : s.memory (s.indices 3)=original (source+j) := by
    rw [h.source_pointer,h.memory_eq]
    apply memoryBlockWrite_outside
    rcases hSeparate with hs|hs
    · right;omega
    · left;omega
  constructor
  · simpa [countedLoopBump,bodyResult] using h.count_eq
  · simp [countedLoopBump,bodyResult,h.counter_eq,h.one]
  · simpa [countedLoopBump,bodyResult] using h.one
  · simpa [countedLoopBump,bodyResult] using h.zero
  · simp [countedLoopBump,bodyResult,h.source_pointer,Nat.add_assoc]
  · simp [countedLoopBump,bodyResult,h.output_pointer,Nat.add_assoc]
  · change Function.update s.memory (s.indices 5) (-s.memory (s.indices 3))=_
    rw [h.output_pointer,hRead,h.memory_eq,memoryBlockWrite_succ]

/-- Every read/store/guard/setup step is charged, including the empty case. -/
theorem negateProgram_correct (count source output : ℕ) (s : MachineState)
    (hp : s.pc=0) (hCount : s.indices 0=count) (hSource : s.indices 15=source)
    (hOutput : s.indices 17=output) (hSeparate : output+count ≤ source ∨ source+count ≤ output) :
    ∃ ticks final, execute negateProgram ticks s=some final ∧ Halted negateProgram final ∧
      final.pc=13 ∧ ticks ≤ 7*count+7 ∧
      (∀ i<count, final.memory (output+i) = -s.memory (source+i)) ∧
      (∀ x, x<output ∨ output+count ≤ x → final.memory x=s.memory x) ∧
      final.indices 0=count ∧ (∀ i, 7 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i=s.registers i) := by
  have hInv : Invariant count source output s.memory 0 (ready s) := by
    constructor <;> simp [ready,hCount,hSource,hOutput,memoryBlockWrite_zero]
  have hBody (j : ℕ) (state : MachineState) (hj : j<count) (hpc : state.pc=6)
      (hCounter : state.indices 1=j) (hLimit : state.indices 0=count)
      (hOne : state.indices 2=1) (h : Invariant count source output s.memory j state) :
      ∃ t result, execute negateProgram t {state with pc:=7}=some result ∧ t ≤ 5 ∧
        result.pc=12 ∧ result.indices 1=j ∧ result.indices 0=count ∧ result.indices 2=1 ∧
        Invariant count source output s.memory (j+1) (countedLoopBump result 1 2 6) := by
    refine ⟨5,bodyResult state,?_,by decide,rfl,?_,?_,?_,body_invariant count source output j s.memory hj state h hSeparate⟩
    · exact body_execute {state with pc:=7} rfl hOne h.zero
    · simpa [bodyResult] using hCounter
    · simpa [bodyResult] using hLimit
    · simpa [bodyResult] using hOne
  obtain ⟨t,final,he,hpc,hCounter,hLimit,hOne,hFinal,ht⟩ :=
    countedLoop_execution negateProgram 1 0 2 6 7 12 13 count 5
      (by decide) (by decide) (by rfl) (by rfl)
      (Invariant count source output s.memory) hBody count 0 (ready s)
      (by omega) rfl (by simp [ready]) (by simp [ready,hCount]) (by simp [ready]) hInv
  have heAll : execute negateProgram (6+t) s=some final := by
    rw [execute_add,setup_execute s hp,Option.bind_some,he]
  refine ⟨6+t,final,heAll,?_,hpc,by omega,?_,?_,hLimit,?_,?_⟩
  · change negateProgram[final.pc]?=some .halt
    rw [hpc];rfl
  · intro i hi
    rw [hFinal.memory_eq]
    exact memoryBlockWrite_inside _ _ _ _ i hi
  · intro x hx
    rw [hFinal.memory_eq]
    exact memoryBlockWrite_outside _ _ _ _ x hx
  · exact execute_keeps_large_indices negateProgram 7 (6+t) s final (by rfl) heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals negateProgram 3 (6+t) s final (by rfl) heAll

theorem negate_words_matrix (before after : ℕ → ℝ) (source output rows cols : ℕ)
    (h : ∀ i<2*rows*cols, after (output+i) = -before (source+i)) :
    NLARectangularCropRoot.readRect after output rows cols = -NLARectangularCropRoot.readRect before source rows cols := by
  funext i j
  have hr := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt i.isLt)
  have hc := j.isLt
  apply Complex.ext <;> dsimp [NLARectangularCropRoot.readRect]
  · exact h _ (by nlinarith)
  · simpa only [Nat.add_assoc] using h (2*(cols*i.val+j.val)+1) (by nlinarith)

end NLASourceWordNegation
