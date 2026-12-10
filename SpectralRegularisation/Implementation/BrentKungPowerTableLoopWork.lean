module

public import SpectralRegularisation.Implementation.BrentKungPowerTableRoundWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableLoop
open DeterministicSpectralRegularisation NLABrentKungPowerTableProgram
  NLABrentKungPowerTableData NLABrentKungPowerTableRound

/-- Every loop iteration is an executed modular multiplication. The invariant
is constructed by initialization and preserved by the actual round theorem. -/
theorem iterate (radix e steps sbase mbase table B : ℕ) (hk : 2≤radix) (he : 0<e)
    (hTable : table+tableWords e steps≤B)
    (hSource : sbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (hSourceSep : sbase+2*e≤table ∨ table+tableWords e steps≤sbase)
    (hModulusSep : mbase+2*(e+1)≤table ∨ table+tableWords e steps≤mbase)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (original : MachineState) :
    ∀ remaining j, j+remaining=steps → ∀ s : MachineState,
      s.pc=address radix 4 → Invariant radix e steps sbase mbase table B p M original j s →
      ∃ ticks final,execute (powerTableProgram radix) ticks s=some final ∧
        final.pc=address radix 4 ∧
        Invariant radix e steps sbase mbase table B p M original steps final ∧
        ticks≤remaining*(NLABrentKungModularProductProgram.productClock radix e+15) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hInv
    have hJ : j=steps := by omega
    subst j
    exact ⟨0,s,rfl,hpc,hInv,by simp⟩
  | succ remaining ih =>
    intro j hj s hpc hInv
    obtain ⟨tr,next,hRound,hNextPc,hNextInv,hRoundClock⟩ :=
      round radix e steps sbase mbase table B j hk he (by omega) hTable hSource hModulus
        hSourceSep hModulusSep p M hM hDegree hp original s hpc hInv
    obtain ⟨tl,final,hLoop,hFinalPc,hFinalInv,hLoopClock⟩ :=
      ih (j+1) (by omega) next hNextPc hNextInv
    refine ⟨tr+tl,final,?_,hFinalPc,hFinalInv,?_⟩
    · rw [execute_add,hRound,Option.bind_some,hLoop]
    · rw [Nat.succ_mul]
      omega

end NLABrentKungPowerTableLoop
