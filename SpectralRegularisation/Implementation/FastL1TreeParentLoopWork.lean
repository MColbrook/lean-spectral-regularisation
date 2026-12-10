module

public import SpectralRegularisation.Implementation.FastL1TreeParentLoopStepWork

@[expose] public section

/-! Actual descending parent loop: one guard and twenty-seven body ticks
per parent, ending with the charged final guard. All dynamic cells retain
their exact representation throughout static-boundary construction. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeParentLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TopTwoCellData
  NLAFastL1TreeParentLoopProgram NLAFastL1TreeParentLoopData NLAFastL1TreeParentLoopStep

theorem parent_suffix_correct (k P treeBase : ℕ) (xs : List Record)
    (s : MachineState) (hp : s.pc=6) (h : Data P xs treeBase k s) :
    ∃ ticks final,execute parentLoopProgram ticks s=some final ∧ Halted parentLoopProgram final ∧
      final.pc=35 ∧ Data P xs treeBase 0 final ∧
      (∀ a,a<treeBase ∨ treeBase+9*k ≤ a → final.memory a=s.memory a) ∧
      (∀ (f : ℕ → ℝ) i a b,Cell s.memory (treeBase+9*i) f a b →
        Cell final.memory (treeBase+9*i) f a b) ∧ ticks ≤ 28*k+1 := by
  induction k generalizing s with
  | zero =>
    have hDone : ¬s.indices 114484<s.indices 114490:=by rw [h.zero,h.counter];simp
    refine ⟨1,{s with pc:=35},guard_false s hp hDone,halted _ rfl,rfl,data_pc h 35,?_,?_,by simp⟩
    · intro a ha;rfl
    · intro f i a b hCell;exact hCell
  | succ k ih =>
    have hMore : s.indices 114484<s.indices 114490:=by rw [h.zero,h.counter];omega
    have hGuard:=guard_true s hp hMore
    obtain ⟨c,hStep,hpc,hData,hOutside,hCells⟩:=parent_step P treeBase k xs {s with pc:=7} rfl (data_pc h 7)
    obtain ⟨t,final,hRest,hHalt,hPcFinal,hDataFinal,hOutFinal,hCellsFinal,hTime⟩:=ih c hpc hData
    refine ⟨1+27+t,final,?_,hHalt,hPcFinal,hDataFinal,?_,?_,?_⟩
    · rw [show 1+27+t=1+(27+t) by omega,execute_add,hGuard,Option.bind_some,
        execute_add,hStep,Option.bind_some]
      exact hRest
    · intro a ha
      exact (hOutFinal a (by omega)).trans (hOutside a (by omega))
    · intro f i a b hCell
      exact hCellsFinal f i a b (hCells f i a b hCell)
    · omega

end NLAFastL1TreeParentLoop
end
