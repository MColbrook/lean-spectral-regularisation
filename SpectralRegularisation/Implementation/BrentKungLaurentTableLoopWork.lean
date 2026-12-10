module

public import SpectralRegularisation.Implementation.BrentKungLaurentTableRoundWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentTableLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentTableProgram NLABrentKungLaurentTableData NLABrentKungLaurentTableRound

theorem iterate (radix e rows source mbase output B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hSource : source+tableWords e rows≤B) (hModulus : mbase+2*(e+1)≤B)
    (hOutput : output+tableWords e rows≤B)
    (hSourceSep : source+tableWords e rows≤output ∨ output+tableWords e rows≤source)
    (hModulusSep : mbase+2*(e+1)≤output ∨ output+tableWords e rows≤mbase)
    (q : ℕ → Polynomial ℂ) (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hq : ∀ r<rows,(q r).degree<(e : WithBot ℕ)) (original : MachineState) :
    ∀ remaining j, j+remaining=rows → ∀ s : MachineState,
      s.pc=address radix 1 → Invariant radix e rows source mbase output B q M original j s →
      ∃ ticks final,execute (rowTableProgram radix) ticks s=some final ∧ final.pc=address radix 1 ∧
        Invariant radix e rows source mbase output B q M original rows final ∧
        ticks≤remaining*(NLABrentKungRawLaurentRowProgram.rawRowClock radix e+14) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hInv
    have hJ : j=rows := by omega
    subst j
    exact ⟨0,s,rfl,hpc,hInv,by simp⟩
  | succ remaining ih =>
    intro j hj s hpc hInv
    obtain ⟨tr,next,hRound,hNextPc,hNextInv,hRoundClock⟩ :=
      round radix e rows source mbase output B j hk he (by omega) hSource hModulus hOutput
        hSourceSep hModulusSep q M hM hDegree hq original s hpc hInv
    obtain ⟨tl,final,hLoop,hFinalPc,hFinalInv,hLoopClock⟩ := ih (j+1) (by omega) next hNextPc hNextInv
    refine ⟨tr+tl,final,?_,hFinalPc,hFinalInv,?_⟩
    · rw [execute_add,hRound,Option.bind_some,hLoop]
    · rw [Nat.succ_mul]
      omega

end NLABrentKungLaurentTableLoop
