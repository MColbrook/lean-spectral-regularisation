module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArgumentsWork

@[expose] public section

/-! Actual internal guarded coefficient division and genuine rectangular
adjoint calls. Stored nonnegative flags are an explicit internal premise;
the full Gram-Schmidt invariant must identify them with produced squares. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorUnaryCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorPrologProgram NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorPrologSSA NLALocalIterationLowNumeratorPrologArguments
open NLALocalIterationLowNumeratorLayout

structure ScaleResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ k : Fin (original.indices 1),
    readComplex final.memory (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
      readComplex initial.memory (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val /
        (initial.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val):ℂ)
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 1 <= a →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem scaleChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial)
    (hFlags : ∀ k : Fin (original.indices 1),0 <= initial.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)) :
    ∃ ticks final,ChainExecution [program scaleAssignments,NLALocalIterationLowProjectionScaleProgram.scaleProgram]
      initial ticks final ∧ ticks <= 42*original.indices 1+12 ∧ ScaleResult original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let a:=run scaleAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct scaleAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hc,hn,hp⟩:=scale_values (h.output_pc 0)
  have hmA : a.memory=initial.memory:=run_memory scaleAssignments {initial with pc:=0}
  have hInput : NLALocalIterationLowProjectionScaleData.Inputs r N P {a with pc:=0}:=⟨hc,hn,hp⟩
  obtain ⟨tg,g,heG,hhG,htG,hrG⟩:=NLALocalIterationLowProjectionScaleExecution.scaleProgram_correct
    r N P {a with pc:=0} rfl hInput (projection_norm_gap d r F) (by intro k;simpa only [hmA] using hFlags k)
  have hg : Core original j q g:=ha.transfer (fun i hi=>hrG.indices i (by
    have hh:=protected_high i hi
    have hb:=protected_helper_banks i hi
    unfold NLALocalIterationLowProjectionScaleData.Outside
    omega))
  have hResult : ScaleResult original j q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro k
      have w:=hrG.words k
      simpa only [hmA] using w
    · intro x hx
      exact (hrG.memory x hx).trans (congrFun hmA x)
    · intro i hi
      exact (hrG.indices i (by unfold Outside NLALocalIterationLowProjectionScaleData.Outside at *;omega)).trans
        (setup_outside scaleAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG.registers i hi).trans (congrFun (run_reals scaleAssignments {initial with pc:=0}) i)
  let ticks:=3+1+(tg+1+0)
  have ht : ticks <= 42*original.indices 1+12 := by
    dsimp [ticks]
    change tg <= 42*r+7 at htG
    dsimp [r] at htG
    omega
  exact ⟨ticks,g,.cons _ _ initial a g 3 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

structure AdjointResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  words : ∀ i : Fin (original.indices 0),∀ k : Fin (original.indices 1),
    readComplex final.memory (basisPlain (original.indices 0) (original.indices 1) (original.indices 31)) (i.val*original.indices 1+k.val)=
      star (readComplex initial.memory (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) (k.val*original.indices 0+i.val))
  memory : ∀ a,(a < transposeBuffer (original.indices 0) (original.indices 1) (original.indices 31) ∨
      transposeBuffer (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 1 <= a) →
    (a < basisPlain (original.indices 0) (original.indices 1) (original.indices 31) ∨
      basisPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(original.indices 1*original.indices 0) <= a) →
      final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem adjointChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial) :
    ∃ ticks final,ChainExecution [program adjointAssignments,NLALocalIterationLowAdjointProgram.adjointProgram]
      initial ticks final ∧ ticks <= NLALocalIterationLowAdjointProgram.clock (original.indices 1) (original.indices 0)+7 ∧
      AdjointResult original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let S:=basisStar d r F
  let T:=transposeBuffer d r F
  let D:=basisPlain d r F
  let a:=run adjointAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct adjointAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hrows,hcols,hsource,hbuffer,houtput⟩:=adjoint_values (h.output_pc 0)
  have hmA : a.memory=initial.memory:=run_memory adjointAssignments {initial with pc:=0}
  have hInput : NLALocalIterationLowAdjointData.Inputs r d S T D {a with pc:=0}:=⟨hrows,hcols,hsource,hbuffer,houtput⟩
  obtain ⟨tg,g,heG,hhG,htG,hrG⟩:=NLALocalIterationLowAdjointExecution.adjointProgram_correct
    r d S T D {a with pc:=0} rfl hInput (basis_adjoint_gaps d r F).1 (basis_adjoint_gaps d r F).2
  have hg : Core original j q g:=ha.transfer (fun i hi=>hrG.indices i (by
    have hh:=protected_high i hi
    have hb:=protected_helper_banks i hi
    unfold NLALocalIterationLowAdjointData.Outside
    omega))
  have hResult : AdjointResult original j q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro i k
      have w:=hrG.words i k
      simpa only [hmA] using w
    · intro x hxT hxD
      exact (hrG.memory x hxT hxD).trans (congrFun hmA x)
    · intro i hi
      exact (hrG.indices i (by unfold Outside NLALocalIterationLowAdjointData.Outside at *;omega)).trans
        (setup_outside adjointAssignments (by simp [setups]) {initial with pc:=0} i hi)
    · intro i hi
      exact (hrG.registers i hi).trans (congrFun (run_reals adjointAssignments {initial with pc:=0}) i)
  let ticks:=5+1+(tg+1+0)
  have ht : ticks <= NLALocalIterationLowAdjointProgram.clock (original.indices 1) (original.indices 0)+7 := by
    dsimp [ticks,d,r] at *
    omega
  exact ⟨ticks,g,.cons _ _ initial a g 5 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

end NLALocalIterationLowNumeratorUnaryCalls
end
