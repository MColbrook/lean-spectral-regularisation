module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightCellWork

@[expose] public section

/-! The finite all-weight loop, with its genuine n times depth clock. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightLoop
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightProgram NLAIndividualReferenceSelectorWeightData
  NLAIndividualReferenceSelectorWeightCell

theorem iterate (initial : MachineState) (hn : 2 ≤ initial.indices 0) (remaining : ℕ) :
    ∀ (j : ℕ) (before : MachineState),j+remaining=initial.indices 0 →
      before.pc=address 1 → Cache initial j before →
      ∃ ticks after,execute weightProgram ticks before=some after ∧
        ticks ≤ (10*depth initial+23)*remaining+1 ∧ after.pc=address 4 ∧
        Cache initial (initial.indices 0) after := by
  induction remaining with
  | zero =>
    intro j before hCount hp h
    have hGuard : ¬before.indices 114200<before.indices 0 := by
      rw [h.counter,h.stable.dimension]
      omega
    refine ⟨1,{before with pc:=address 4},?_,by omega,rfl,?_⟩
    · simpa only [if_neg hGuard] using guard_execute before hp
    · have hj : j=initial.indices 0:=by omega
      rw [←hj]
      exact cache_pc_transfer h (address 4)
  | succ remaining ih =>
    intro j before hCount hp h
    obtain ⟨a,middle,heA,ha,hpc,hMiddle⟩:=cell_correct initial before j hn hp h (by omega)
    obtain ⟨b,after,heB,hb,hEnd,hAfter⟩:=ih (j+1) middle (by omega) hpc hMiddle
    refine ⟨a+b,after,?_,?_,hEnd,hAfter⟩
    · rw [execute_add,heA,Option.bind_some]
      exact heB
    · rw [Nat.mul_succ]
      omega

end NLAIndividualReferenceSelectorWeightLoop
end
