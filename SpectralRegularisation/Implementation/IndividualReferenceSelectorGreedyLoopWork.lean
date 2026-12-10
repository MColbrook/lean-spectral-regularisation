module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyStepsWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyCacheWork

@[expose] public section

/-! Actual descending table execution. Its loop returns the recursively
specified binary exponent; no supplied exponent or trace supports it. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyLoop
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorGreedyCode
  NLAIndividualReferenceSelectorGreedySteps NLAIndividualReferenceSelectorGreedyCache
  NLAIndividualReferenceSelectorPowerMath NLAIndividualReferenceSelectorGreedyMath

theorem iterate (initial : MachineState)
    (hTable : ∀ i,i < initial.indices 114181 →
      initial.memory (initial.indices 114180+i)=powerValue i) (j : ℕ) :
    ∀ (g : ℕ) (p : ℝ) (before : MachineState),j ≤ initial.indices 114181 →
      before.pc=11 → Cache initial j g p before →
      ∃ ticks q after,execute greedyProgram ticks before=some after ∧ ticks ≤ 10*j+1 ∧
        after.pc=21 ∧ Cache initial 0 (greedy (ratioValue initial) j g p) q after := by
  induction j with
  | zero =>
    intro g p before hj hp h
    refine ⟨1,p,{before with pc:=21},stop_execute before hp h.zero h.level,by omega,rfl,?_⟩
    exact cache_pc_transfer h 21
  | succ j ih =>
    intro g p before hj hp h
    have hWord:=hTable j (by omega)
    obtain ⟨a,ha,heA⟩:=loop_execute before hp h.one h.two h.zero (by rw [h.level];omega)
    have hNext:=descended_cache h
    simp only [Nat.add_sub_cancel] at hNext
    obtain ⟨b,q,after,heB,hb,hEnd,hAfter⟩:=ih (nextGamma before) (nextPower before)
      (descended before) (by omega) rfl hNext
    have hGreedy : greedy (ratioValue initial) j (nextGamma before) (nextPower before)=
        greedy (ratioValue initial) (j+1) g p := by
      rw [next_gamma h hWord,next_power h hWord]
      simp only [greedy,powerValue]
      split_ifs <;> simp_all only [if_true,if_false,Nat.add_zero]
    refine ⟨a+b,q,after,?_,by omega,hEnd,?_⟩
    · rw [execute_add,heA,Option.bind_some]
      exact heB
    · simpa only [hGreedy] using hAfter

end NLAIndividualReferenceSelectorGreedyLoop
end
