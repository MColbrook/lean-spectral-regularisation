module

public import SpectralRegularisation.Implementation.FastL1SweepOuterStepWork

@[expose] public section

/-! Full executed outer loop with an amortized insertion counter. The
clock counts each point insertion once and every query/decoder once;
all final failed guards are included. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepOuterLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1SweepSourceModel NLAFastL1SweepProgram
  NLAFastL1SweepRoute NLAFastL1SweepData NLAFastL1SweepOuterStep

theorem outer_suffix_correct (remaining n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hTotal : i+remaining=n) (hp : s.pc=9)
    (h : Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hSize : n ≤ 2^D)
    (hSepXTree : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOutTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase)
    (hSepOutX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase) :
    ∃ ticks finishCounter final,execute sweepProgram ticks s=some final ∧ Halted sweepProgram final ∧
      Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline n finishCounter final ∧
      k ≤ finishCounter ∧ finishCounter ≤ n ∧
      (∀ a,(a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a) → (a<outBase ∨ outBase+n ≤ a) → final.memory a=s.memory a) ∧
      ticks ≤ remaining*(52*D+74)+(n-k)*(44*D+44)+1 := by
  induction remaining generalizing i k s with
  | zero=>
    have hEnd : i=n:=by omega
    subst i
    have hGuard : ¬s.indices 114703<s.indices 114700:=by
      rw [h.shared.query_position,h.shared.params.inputs.count]
      omega
    have hStep : execute sweepProgram 1 s=some {s with pc:=177}:=by
      simpa only [if_neg hGuard] using outer_guard s hp
    exact ⟨1,k,{s with pc:=177},hStep,halted _ rfl,outer_pc h 177,le_rfl,h.shared.insert_bound,
      fun _ _ _=>rfl,by omega⟩
  | succ remaining ih=>
    have hi : i<n:=by omega
    obtain ⟨ts,kMid,c,hStep,hpcC,hC,hLowMid,hHighMid,hOutsideS,htS⟩:=outer_step n xBase outBase treeBase D source i k original sx sy
      xs ys xLabels yLabels baseline s hModel hp h hi hSize hSepXTree hSepOutTree hSepOutX
    obtain ⟨tr,kFinal,final,hRest,hHalt,hFinal,hLowFinal,hHighFinal,hOutsideR,htR⟩:=
      ih (i+1) kMid c (by omega) hpcC hC
    have hCost : (kMid-k)*(44*D+44)+(52*D+74)+remaining*(52*D+74)+(n-kMid)*(44*D+44)=
        (remaining+1)*(52*D+74)+(n-k)*(44*D+44):=by
      rw [show n-k=(kMid-k)+(n-kMid) by omega]
      simp only [Nat.add_mul,Nat.one_mul]
      ring
    refine ⟨ts+tr,kFinal,final,?_,hHalt,hFinal,by omega,hHighFinal,?_,by omega⟩
    · rw [execute_add,hStep,Option.bind_some]
      exact hRest
    · intro a hTree hOut
      exact (hOutsideR a hTree hOut).trans (hOutsideS a hTree hOut)

end NLAFastL1SweepOuterLoop
end
