module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontCellWork

@[expose] public section

/-! The exact finite all-point loop, with all guard/call/return costs. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontLoop
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorFrontProgram
  NLAIndividualReferenceSelectorFrontData NLAIndividualReferenceSelectorFrontCell

theorem iterate (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (hb : SourcesBefore initial) (remaining : ℕ) :
    ∀ (j : ℕ) (before : MachineState),j+remaining=initial.indices 0 →
      before.pc=address 2 → Cache initial j before →
      ∃ ticks after,execute frontProgram ticks before=some after ∧
        ticks ≤ (50*(initial.indices 0+1)+12)*remaining+1 ∧
        after.pc=address 5 ∧ Cache initial (initial.indices 0) after := by
  induction remaining with
  | zero =>
    intro j before hCount hp h
    have hGuard : ¬before.indices 114106<before.indices 114100 := by
      rw [h.counter,h.count]
      omega
    refine ⟨1,{before with pc:=address 5},?_,by omega,rfl,?_⟩
    · simpa only [if_neg hGuard] using guard_execute before hp
    · have hj : j=initial.indices 0 := by omega
      rw [←hj]
      exact cache_pc_transfer h (address 5)
  | succ remaining ih =>
    intro j before hCount hp h
    obtain ⟨a,middle,heA,ha,hpc,hMiddle⟩:=cell_correct initial before j hn hb hp h (by omega)
    obtain ⟨b,after,heB,hb,hEnd,hAfter⟩:=ih (j+1) middle (by omega) hpc hMiddle
    refine ⟨a+b,after,?_,?_,hEnd,hAfter⟩
    · rw [execute_add,heA,Option.bind_some]
      exact heB
    · rw [Nat.mul_succ]
      omega

end NLAIndividualReferenceSelectorFrontLoop
end
