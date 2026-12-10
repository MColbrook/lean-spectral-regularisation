module

public import SpectralRegularisation.Implementation.FastL1TreeLeafMachineWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryDataWork

@[expose] public section

/-! Exact leaf-boundary initialization from an actual record. All source
reads precede all writes, so no separation premise is required by this
small callee. The caller derives its whole-array preservation separately. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafCorrect
open DeterministicSpectralRegularisation NLARealRegisterFrames NLAFastL1Record
  NLAFastL1TreeLeafMachine NLAFastL1TreeBoundaryData

theorem keeps_index (i : ℕ) (hi : i<114472 ∨ 114476 ≤ i) : programKeepsIndex leafProgram i := by
  simp [programKeepsIndex,leafProgram,Instruction.indexDestination]
  omega

theorem real_writes : programRealWritesBelow leafProgram 3 := by
  unfold programRealWritesBelow
  decide

theorem exact_memory (s : MachineState) (source destination : ℕ) (r : Record)
    (hS : s.indices 114470=source) (hD : s.indices 114471=destination)
    (hRead : readRecord s.memory source 0=r) :
    (written (loaded s)).memory=put s.memory destination 1 (key r) (label r) := by
  have hk:=congrArg key hRead
  have hl:=congrArg label hRead
  simp only [read_key,read_label,Nat.mul_zero,Nat.add_zero] at hk hl
  simp [written,loaded,put,hS,hD,hk,hl]

theorem leafProgram_correct (s : MachineState) (hp : s.pc=0)
    (source destination : ℕ) (r : Record) (hS : s.indices 114470=source)
    (hD : s.indices 114471=destination) (hRead : readRecord s.memory source 0=r) :
    ∃ final,execute leafProgram 10 s=some final ∧ Halted leafProgram final ∧
      Boundary final.memory destination (some r) ∧
      (∀ a,a<destination ∨ destination+3 ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114472 ∨ 114476 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=s.registers i) := by
  have he:=leaf_execute s hp
  have hm:=exact_memory s source destination r hS hD hRead
  refine ⟨written (loaded s),he,halted _ rfl,?_,?_,?_,?_⟩
  · rw [hm];exact put_some _ _ _
  · intro a ha;rw [hm];exact put_outside _ _ _ _ _ a ha
  · intro i hi;exact execute_keeps_index leafProgram i 10 s _ (keeps_index i hi) he
  · exact execute_keeps_large_reals leafProgram 3 10 s _ real_writes he

end NLAFastL1TreeLeafCorrect
end
