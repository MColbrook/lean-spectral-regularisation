module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArgumentsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologGeometryWork

@[expose] public section

/-! Actual residual subtraction and its ordinary sum of squared words.
The flag value is computed from memory by the fixed loop, including d0.
No positivity or nonzero residual is required for this computation. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorResidualCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorPrologArguments
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorPrologGeometry

structure SubtractResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ z,z < 2*original.indices 0 →
    final.memory (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)+z)=
      initial.memory (NLALocalIterationLowNumeratorLayout.input (original.indices 0) (original.indices 1) (original.indices 31)+z)-
        initial.memory (sumVector (original.indices 0) (original.indices 1) (original.indices 31)+z)
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem subtractChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) :
    ∃ ticks final,ChainExecution [program subtractAssignments,NLARealWordSubtract.subtractProgram]
      initial ticks final ∧ ticks <= 18*original.indices 0+13 ∧ SubtractResult original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let S:=sumVector d r F
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let a:=run subtractAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct subtractAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hc,hx,hs,hr⟩:=subtract_values (h.output_pc 0)
  obtain ⟨tg,g,heG,hhG,_,htG,hwG,hmG,_,hiG,hrG⟩:=
    NLARealWordSubtract.subtractProgram_correct (2*d) X S R {a with pc:=0}
      rfl hc hx hs hr (Or.inr (subtraction_gaps d r F).1) (Or.inr (subtraction_gaps d r F).2)
  have hg : Core original j q g:=ha.transfer (fun i hi=>hiG i (by have h:=protected_high i hi;omega))
  have hmA : a.memory=initial.memory:=run_memory subtractAssignments {initial with pc:=0}
  have hResult : SubtractResult original j q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro z hz
      have w:=hwG z hz
      simpa only [hmA] using w
    · intro x hx
      exact (hmG x hx).trans (congrFun hmA x)
    · intro i hi
      exact (hiG i (by unfold Outside at hi;omega)).trans
        (setup_outside subtractAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG i (by omega)).trans (congrFun (run_reals subtractAssignments {initial with pc:=0}) i)
  let ticks:=4+1+(tg+1+0)
  have ht : ticks <= 18*original.indices 0+13 := by dsimp [ticks,d] at *;omega
  exact ⟨ticks,g,.cons _ _ initial a g 4 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

structure SquareResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  value : final.registers 64=NLAVectorSquaredSumProgram.value (original.indices 0) 1
    (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory
  memory : final.memory=initial.memory
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem squareChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) :
    ∃ ticks final,ChainExecution [program squareAssignments,NLAVectorSquaredSumProgram.squaredSumProgram]
      initial ticks final ∧ ticks <= 10*original.indices 0+12 ∧ SquareResult original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let a:=run squareAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct squareAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hc,hr,hs⟩:=square_values (h.output_pc 0)
  have hInput : NLAVectorSquaredSumData.Inputs d R 1 {a with pc:=0}:=⟨hc,hr,hs⟩
  obtain ⟨g,heG,hhG,_,hG⟩:=NLAVectorSquaredSumLoop.squaredSumProgram_correct d R 1 {a with pc:=0} rfl hInput
  have hg : Core original j q g:=ha.transfer (fun i hi=>hG.indices i (by have h:=protected_high i hi;omega))
  have hmA : a.memory=initial.memory:=run_memory squareAssignments {initial with pc:=0}
  have hResult : SquareResult original j q initial g := by
    refine ⟨hg,?_,hG.memory.trans hmA,?_,?_⟩
    · simpa only [hmA] using hG.sum
    · intro i hi
      exact (hG.indices i (by unfold Outside at hi;omega)).trans
        (setup_outside squareAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hG.reals i (by omega)).trans (congrFun (run_reals squareAssignments {initial with pc:=0}) i)
  let ticks:=3+1+(7+10*d+1+0)
  have ht : ticks <= 10*original.indices 0+12 := by dsimp [ticks,d];omega
  exact ⟨ticks,g,.cons _ _ initial a g 3 _ heA hhA
    (.cons _ [] a g g (7+10*d) 0 heG hhG (.nil g)),ht,hResult⟩

end NLALocalIterationLowNumeratorResidualCalls
end
