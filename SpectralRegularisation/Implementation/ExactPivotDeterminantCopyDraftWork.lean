module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantProgramDraftWork

@[expose] public section

/-! The literal six-step word-copy body and its complete guard/body/jump loop. The original
source and copy invariants are mathematical snapshots; no table or trace is supplied to the
program. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def copiedWord (s : MachineState) (v : ℝ) : MachineState :=
  { s with
    pc := 15
    registers := Function.update s.registers 4 v
    indices := Function.update (Function.update (Function.update s.indices
      42611 (s.indices 42611+1)) 42612 (s.indices 42612+1)) 42610 (s.indices 42610+1)
    memory := Function.update s.memory (s.indices 42612) v }

theorem copiedWord_execute (s : MachineState) (hp : s.pc=16)
    (hOne : s.indices 42601=1) (v : ℝ) (hv : s.memory (s.indices 42611)=v) :
    execute determinantProgram 6 s=some (copiedWord s v) := by
  simp [execute,step,determinantProgram,hp,hOne,hv,copiedWord]

structure CopyInvariant (original : ℕ→ℝ) (count source arena j : ℕ) (s : MachineState) : Prop where
  count : s.indices 42607=count
  one : s.indices 42601=1
  counter : s.indices 42610=j
  sourcePointer : s.indices 42611=source+j
  destinationPointer : s.indices 42612=arena+j
  words : s.memory=memoryBlockWrite original arena j (fun q=>original (source+q))

theorem copyInvariant_next (original : ℕ→ℝ) (count source arena j : ℕ)
    (hSeparate : source+count ≤ arena) (hj : j < count) (s : MachineState)
    (h : CopyInvariant original count source arena j s) :
    CopyInvariant original count source arena (j+1) (copiedWord s (s.memory (s.indices 42611))) := by
  have hv : s.memory (s.indices 42611)=original (source+j) := by
    rw [h.sourcePointer,h.words]
    exact memoryBlockWrite_outside original arena j (fun q=>original (source+q))
      (source+j) (Or.inl (by omega))
  constructor
  · simpa [copiedWord] using h.count
  · simpa [copiedWord] using h.one
  · simp [copiedWord,h.counter]
  · simp [copiedWord,h.sourcePointer,Nat.add_assoc]
  · simp [copiedWord,h.destinationPointer,Nat.add_assoc]
  · change Function.update s.memory (s.indices 42612) (s.memory (s.indices 42611))=_
    rw [hv,h.words,h.destinationPointer,memoryBlockWrite_succ]

theorem copy_loop (original : ℕ→ℝ) (count source arena : ℕ)
    (hSeparate : source+count ≤ arena) (s : MachineState) (hp : s.pc=15)
    (h : CopyInvariant original count source arena 0 s) :
    ∃ final,execute determinantProgram (7*count+1) s=some final ∧ final.pc=22 ∧
      final.memory=memoryBlockWrite original arena count (fun q=>original (source+q)) := by
  have loop : ∀ (remaining j : ℕ),count=j+remaining → ∀ state : MachineState,
      state.pc=15 → CopyInvariant original count source arena j state →
      ∃ final,execute determinantProgram (7*remaining+1) state=some final ∧ final.pc=22 ∧
        final.memory=memoryBlockWrite original arena count (fun q=>original (source+q)) := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hCount state hpc hi
      have heq : j=count := by omega
      refine ⟨{state with pc:=22},?_,rfl,?_⟩
      · simp [execute,step,determinantProgram,hpc,hi.counter,hi.count,heq]
      · simpa only [heq] using hi.words
    | succ remaining ih =>
      intro j hCount state hpc hi
      have hj : j < count := by omega
      let next:=copiedWord state (state.memory (state.indices 42611))
      have hBody : execute determinantProgram 7 state=some next := by
        have he:=copiedWord_execute {state with pc:=16} rfl hi.one
          (state.memory (state.indices 42611)) rfl
        have hGuard : execute determinantProgram 1 state=some {state with pc:=16} := by
          simp [execute,step,determinantProgram,hpc,hi.counter,hi.count,hj]
        rw [show 7=1+6 from rfl,execute_add,hGuard,Option.bind_some]
        simpa [copiedWord,next] using he
      have hn : CopyInvariant original count source arena (j+1) next :=
        copyInvariant_next original count source arena j hSeparate hj state hi
      obtain ⟨final,he,hf,hm⟩:=ih (j+1) (by omega) next rfl hn
      refine ⟨final,?_,hf,hm⟩
      rw [show 7*(remaining+1)+1=7+(7*remaining+1) by omega,execute_add,hBody]
      exact he
  exact loop count 0 (by omega) s hp h

end NLAExactPivotDeterminantDraft
