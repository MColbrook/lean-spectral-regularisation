module

public import SpectralRegularisation.Implementation.FastL1SweepQueryMinimumWork
public import SpectralRegularisation.Implementation.FastL1SweepQueryPositiveWork

@[expose] public section

/-! One complete actual query after its equal-key insertion prefix is
finished. Empty and nonempty results both advance the original-label
output invariant; the decoder clock is included in the uniform bound. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepQueryComplete
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes NLAFastL1SweepPrefixMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepData NLAFastL1SweepQueryMinimum
  NLAFastL1SweepQueryEmpty NLAFastL1SweepQueryPositive

theorem query_complete (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=84)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hSize : n ≤ 2^D) (hComplete : inserted xLabels k=keyPrefix xs xLabels (key (xs.getD i defaultRecord)))
    (hSepX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase)
    (hSepTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ final.pc=9 ∧
      Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) k final ∧
      (∀ a,a<outBase ∨ outBase+n ≤ a → final.memory a=s.memory a) ∧ ticks ≤ 52*D+66 := by
  obtain ⟨tm,e,hMinRun,hFetch,hInner,hMin,hLabel,hMemory,htM⟩:=query_minimum n xBase outBase treeBase D source i k
    original sx sy xs ys xLabels yLabels baseline s hModel hp h hSize hComplete
  rcases hMin with ⟨hFlag,hEmpty⟩|⟨hFlag,j,hMember,hValue,hMinimum⟩
  · obtain ⟨final,hTail,hpc,hOuter,hMemTail⟩:=empty_query_tail n xBase outBase treeBase D source i k original sx sy
      xs ys xLabels yLabels baseline e hModel hInner hFetch hFlag hEmpty hSepX hSepTree
    refine ⟨tm+3,final,?_,hpc,hOuter,fun a _=>congrFun (hMemTail.trans hMemory) a,by omega⟩
    rw [execute_add,hMinRun,Option.bind_some]
    exact hTail
  · obtain ⟨tt,final,hTail,hpc,hOuter,hOutside,htT⟩:=positive_query_tail n xBase outBase treeBase D source i k j original sx sy
      xs ys xLabels yLabels baseline e hModel hInner hFetch hFlag hMember hValue hMinimum hLabel hSize hSepX hSepTree
    refine ⟨tm+tt,final,?_,hpc,hOuter,?_,by omega⟩
    · rw [execute_add,hMinRun,Option.bind_some]
      exact hTail
    · intro a ha
      exact (hOutside a ha).trans (congrFun hMemory a)

end NLAFastL1SweepQueryComplete
end
