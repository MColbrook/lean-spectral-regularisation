module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCopyBackArgumentsWork

@[expose] public section

/-! Actual early basis/coefficient row writes, through the linear late
conjugate and copyback kernel. All call ABI values and both separations
are constructed from the original dimensions and current column. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCopyBackCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorCopyBackArguments
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorUpdateGeometry

structure Result (original : MachineState) (j q count S T D : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ k : ℕ,k < count → readComplex final.memory D k=star (readComplex initial.memory S k)
  memory : ∀ a,(a < T ∨ T+2*count <= a) → (a < D ∨ D+2*count <= a) → final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem callChain_correct (xs : List Assignment) (hx : xs∈setups) (count S T D : ℕ)
    (original : MachineState) (j q : ℕ) (initial : MachineState) (h : Core original j q initial)
    (hi : NLALocalIterationLowNumeratorConjugateCopyData.Inputs count S T D (run xs {initial with pc:=0}))
    (hST : S+2*count <= T) (hDT : D+2*count <= T) :
    ∃ ticks final,ChainExecution [program xs,NLALocalIterationLowNumeratorConjugateCopyProgram.conjugateCopyProgram]
      initial ticks final ∧ ticks <= 49*count+xs.length+35 ∧ Result original j q count S T D initial final := by
  let a:=run xs {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct xs {initial with pc:=0} rfl
  have ha : Core original j q a:=setup_core xs hx (h.output_pc 0)
  have hi0 : NLALocalIterationLowNumeratorConjugateCopyData.Inputs count S T D {a with pc:=0}:=by exact {hi with}
  obtain ⟨tg,g,heG,hhG,htG,hG⟩:=NLALocalIterationLowNumeratorConjugateCopyExecution.conjugateCopyProgram_correct
    count S T D {a with pc:=0} rfl hi0 hST hDT
  have hg : Core original j q g:=ha.transfer (fun i hi=>hG.indices i (by
    have hh:=protected_high i hi
    have hb:=protected_helper_banks i hi
    unfold NLALocalIterationLowNumeratorConjugateCopyData.Outside
    omega))
  have hmA : a.memory=initial.memory:=run_memory xs {initial with pc:=0}
  have hResult : Result original j q count S T D initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro k hk
      have w:=hG.words k hk
      simpa only [hmA] using w
    · intro x hxT hxD
      exact (hG.memory x hxT hxD).trans (congrFun hmA x)
    · intro i hi
      exact (hG.indices i (by unfold Outside NLALocalIterationLowNumeratorConjugateCopyData.Outside at *;omega)).trans
        (setup_outside xs hx {initial with pc:=0} i hi)
    · intro i hi
      exact (hG.registers i hi).trans (congrFun (run_reals xs {initial with pc:=0}) i)
  let ticks:=xs.length+1+(tg+1+0)
  have ht : ticks <= 49*count+xs.length+35 := by
    change tg <= 49*count+33 at htG
    dsimp [ticks]
    omega
  exact ⟨ticks,g,.cons _ _ initial a g xs.length _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

theorem normalizedChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) (hj : j < original.indices 1) :
    ∃ ticks final,ChainExecution [program normalizedAssignments,NLALocalIterationLowNumeratorConjugateCopyProgram.conjugateCopyProgram]
      initial ticks final ∧ ticks <= 49*original.indices 0+42 ∧ Result original j q (original.indices 0)
        (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31))
        (normalizedStar (original.indices 0) (original.indices 1) (original.indices 31))
        (basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0)) initial final := by
  obtain ⟨_,hi⟩:=normalized_values (h.output_pc 0)
  obtain ⟨ticks,final,he,ht,hr⟩:=callChain_correct normalizedAssignments (by simp [setups]) _ _ _ _ original j q initial h hi
    (normalized_copy_gaps (original.indices 0) (original.indices 1) (original.indices 31) j hj).1
    (normalized_copy_gaps (original.indices 0) (original.indices 1) (original.indices 31) j hj).2
  refine ⟨ticks,final,he,?_,hr⟩
  change ticks <= 49*original.indices 0+7+35 at ht
  omega

theorem coefficientChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) (hj : j < original.indices 1) :
    ∃ ticks final,ChainExecution [program coefficientAssignments,NLALocalIterationLowNumeratorConjugateCopyProgram.conjugateCopyProgram]
      initial ticks final ∧ ticks <= 49*original.indices 1+42 ∧ Result original j q (original.indices 1)
        (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31))
        (coefficientTempStar (original.indices 0) (original.indices 1) (original.indices 31))
        (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 1)) initial final := by
  obtain ⟨_,hi⟩:=coefficient_values (h.output_pc 0)
  obtain ⟨ticks,final,he,ht,hr⟩:=callChain_correct coefficientAssignments (by simp [setups]) _ _ _ _ original j q initial h hi
    (coefficient_copy_gaps (original.indices 0) (original.indices 1) (original.indices 31) j hj).1
    (coefficient_copy_gaps (original.indices 0) (original.indices 1) (original.indices 31) j hj).2
  refine ⟨ticks,final,he,?_,hr⟩
  change ticks <= 49*original.indices 1+7+35 at ht
  omega

end NLALocalIterationLowNumeratorCopyBackCalls
end
