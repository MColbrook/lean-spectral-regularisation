module

public import SpectralRegularisation.Implementation.FastL1SweepPrepareWork
public import SpectralRegularisation.Implementation.FastL1SweepInsertLoopWork
public import SpectralRegularisation.Implementation.FastL1SweepQueryCompleteWork

@[expose] public section

/-! One complete outer sweep iteration. The insertion counter advances
monotonically by its actual newly inserted count, giving an amortized
clock without assuming a prefix, trace or running-time certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepOuterStep
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1SweepSourceModel NLAFastL1SweepProgram
  NLAFastL1SweepData NLAFastL1SweepPrepare NLAFastL1SweepInsertLoop NLAFastL1SweepQueryComplete

theorem outer_step (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=9)
    (h : Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hi : i<n) (hSize : n ≤ 2^D)
    (hSepXTree : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOutTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase)
    (hSepOutX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase) :
    ∃ ticks finishCounter final,execute sweepProgram ticks s=some final ∧ final.pc=9 ∧
      Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) finishCounter final ∧
      k ≤ finishCounter ∧ finishCounter ≤ n ∧
      (∀ a,(a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a) → (a<outBase ∨ outBase+n ≤ a) → final.memory a=s.memory a) ∧
      ticks ≤ (finishCounter-k)*(44*D+44)+(52*D+74) := by
  obtain ⟨u,hPrepare,hpcU,hInnerU,hMemU⟩:=prepare_query n xBase outBase treeBase D source i k original sx sy
    xs ys xLabels yLabels baseline s hModel hp h hi
  obtain ⟨ti,finishCounter,v,hInsert,hpcV,hInnerV,hLow,hHigh,hSet,hOutsideI,htI⟩:=
    insertion_until (n-k) n xBase outBase treeBase D source i k original sx sy xs ys xLabels yLabels baseline u
      hModel (by have hK:=h.shared.insert_bound;omega) hpcU hInnerU hSize hSepXTree hSepOutTree
  obtain ⟨tq,final,hQuery,hpcFinal,hOuter,hOutsideQ,htQ⟩:=query_complete n xBase outBase treeBase D source i finishCounter original sx sy
    xs ys xLabels yLabels baseline v hModel hpcV hInnerV hSize hSet hSepOutX hSepOutTree
  refine ⟨5+ti+tq,finishCounter,final,?_,hpcFinal,hOuter,hLow,hHigh,?_,by omega⟩
  · rw [show 5+ti+tq=5+(ti+tq) by omega,execute_add,hPrepare,Option.bind_some,execute_add,hInsert,Option.bind_some]
    exact hQuery
  · intro a hTree hOut
    exact (hOutsideQ a hOut).trans ((hOutsideI a hTree).trans (congrFun hMemU a))

end NLAFastL1SweepOuterStep
end
