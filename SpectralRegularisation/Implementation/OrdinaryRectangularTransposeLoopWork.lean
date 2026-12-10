module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeRoundWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeLoop
open DeterministicSpectralRegularisation NLAOrdinaryRectangularTransposeProgram
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeRound

theorem iterate (rows cols source output : ℕ) (hSeparate : Separated rows cols source output)
    (original : MachineState) :
    ∀ remaining j,j+remaining=cols → ∀ s : MachineState,s.pc=address 1 →
      Invariant rows cols source output original j s →
      ∃ ticks final,execute transposeProgram ticks s=some final ∧ final.pc=address 1 ∧
        Invariant rows cols source output original cols final ∧ ticks≤remaining*(11*rows+21) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hInv
    have hJ : j=cols := by omega
    subst j
    exact ⟨0,s,rfl,hpc,hInv,by simp⟩
  | succ remaining ih =>
    intro j hj s hpc hInv
    obtain ⟨tr,next,hRound,hNextPc,hNextInv,hRoundClock⟩ := round rows cols source output j
      (by omega) hSeparate original s hpc hInv
    obtain ⟨tl,final,hLoop,hFinalPc,hFinalInv,hLoopClock⟩ := ih (j+1) (by omega) next hNextPc hNextInv
    refine ⟨tr+tl,final,?_,hFinalPc,hFinalInv,?_⟩
    · rw [execute_add,hRound,Option.bind_some,hLoop]
    · rw [Nat.succ_mul]
      omega

end NLAOrdinaryRectangularTransposeLoop
