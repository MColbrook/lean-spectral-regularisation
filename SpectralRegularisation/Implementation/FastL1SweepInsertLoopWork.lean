module

public import SpectralRegularisation.Implementation.FastL1SweepInsertStepWork
public import SpectralRegularisation.Implementation.FastL1SweepInsertStopWork

@[expose] public section

/-! Complete executed insertion-until loop. Successful insertions, rather
than an assumed sorted prefix or supplied trace, advance the active set.
The actual number of newly inserted points is charged explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepInsertLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes NLAFastL1SweepPrefixMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepData
  NLAFastL1SweepInsertStep NLAFastL1SweepInsertStop

theorem insertion_until (remaining n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hTotal : k+remaining=n) (hp : s.pc=14)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hSize : n ≤ 2^D)
    (hSepX : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOut : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    ∃ ticks finishCounter final,execute sweepProgram ticks s=some final ∧ final.pc=84 ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i finishCounter final ∧
      k ≤ finishCounter ∧ finishCounter ≤ n ∧
      inserted xLabels finishCounter=keyPrefix xs xLabels (key (xs.getD i defaultRecord)) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a) ∧
      ticks ≤ (finishCounter-k)*(44*D+44)+3 := by
  induction remaining generalizing k s with
  | zero=>
    have hEnd : k=n:=by omega
    obtain ⟨final,he,hpc,hFinal,hSet,hMemory⟩:=complete_stop n xBase outBase treeBase D source i k original sx sy
      xs ys xLabels yLabels baseline s hModel hp h hEnd
    exact ⟨1,k,final,he,hpc,hFinal,le_rfl,h.shared.insert_bound,hSet,
      fun a _=>congrFun hMemory a,by simp⟩
  | succ remaining ih=>
    have hk : k<n:=by omega
    by_cases hAbove : key (xs.getD i defaultRecord)<key (xs.getD k defaultRecord)
    · obtain ⟨final,he,hpc,hFinal,hSet,hMemory⟩:=above_stop n xBase outBase treeBase D source i k original sx sy
        xs ys xLabels yLabels baseline s hModel hp h hk hAbove
      exact ⟨3,k,final,he,hpc,hFinal,le_rfl,h.shared.insert_bound,hSet,
        fun a _=>congrFun hMemory a,by simp⟩
    · obtain ⟨ti,c,hStep,hpc,hNext,hOutside,htI⟩:=insert_step n xBase outBase treeBase D source i k original sx sy
        xs ys xLabels yLabels baseline s hModel hp h hSize hk (le_of_not_gt hAbove) hSepX hSepOut
      obtain ⟨tr,kFinal,final,hRest,hpcFinal,hFinal,hLow,hHigh,hSet,hOutFinal,htR⟩:=
        ih (k+1) c (by omega) hpc hNext
      have hCost : (kFinal-(k+1))*(44*D+44)+(44*D+44)=(kFinal-k)*(44*D+44):=by
        rw [show kFinal-k=(kFinal-(k+1))+1 by omega,Nat.add_mul,Nat.one_mul]
      refine ⟨ti+tr,kFinal,final,?_,hpcFinal,hFinal,by omega,hHigh,hSet,?_,by omega⟩
      · rw [execute_add,hStep,Option.bind_some]
        exact hRest
      · intro a ha
        exact (hOutFinal a ha).trans (hOutside a ha)

end NLAFastL1SweepInsertLoop
end
