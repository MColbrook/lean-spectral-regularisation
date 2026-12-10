module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointCellWork

@[expose] public section

/-! The actual finite scan loop. A proof-side remaining count proves
termination of the fixed ordinary branch graph, with its literal clock. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointLoop
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorPointProgram
  NLAIndividualReferenceSelectorPointCache NLAIndividualReferenceSelectorPointCell

theorem iterate (initial : MachineState) (remaining : ℕ) :
    ∀ (j : ℕ) (before : MachineState),j+remaining=initial.indices 114100 →
      before.pc=address 3 → Cache initial j before →
      ∃ ticks after,execute pointProgram ticks before=some after ∧
        ticks ≤ 19*remaining+1 ∧ after.pc=address 9 ∧ Cache initial (initial.indices 114100) after := by
  induction remaining with
  | zero =>
    intro j before hCount hp h
    have hn:=h.metadata 114100 (by unfold StableIndex;decide)
    have hGuard : ¬before.indices 114110<before.indices 114100 := by rw [h.counter,hn];omega
    refine ⟨1,{before with pc:=address 9},?_,by omega,rfl,?_⟩
    · simpa only [if_neg hGuard] using guard_execute before hp
    · have hj : j=initial.indices 114100 := by omega
      rw [←hj]
      exact h.pc_transfer (address 9)
  | succ remaining ih =>
    intro j before hCount hp h
    have hj : j < initial.indices 114100 := by omega
    obtain ⟨a,middle,heA,ha,hpc,hMiddle⟩:=cell_correct initial before j hp h hj
    obtain ⟨b,after,heB,hb,hEnd,hAfter⟩:=ih (j+1) middle (by omega) hpc hMiddle
    refine ⟨a+b,after,?_,by omega,hEnd,hAfter⟩
    rw [execute_add,heA,Option.bind_some]
    exact heB

end NLAIndividualReferenceSelectorPointLoop
end
