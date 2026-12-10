module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorNormalizeArgumentsWork

@[expose] public section

/-! Actual positive residual normalization and its recomputed squared flag.
The only numerical precondition is strict positivity of the actual source
squared sum, derived later from the executed branch. All scalar factors
are produced by the reused normalization code and retained explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorNormalizeCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorNormalizeProgram
open NLALocalIterationLowNumeratorNormalizeArguments

structure NormalizeResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  first_positive : 0 < final.registers 70
  second_positive : 0 < final.registers 78
  scale_positive : 0 < final.registers 70*final.registers 78
  words : ∀ i : Fin (original.indices 0),readComplex final.memory
    (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) i.val=
      readComplex initial.memory
        (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) i.val /
          ((final.registers 70*final.registers 78:ℝ):ℂ)
  squared_window : (64/81:ℝ) <= NLAVectorSquaredSumProgram.value (original.indices 0) 1
    (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) final.memory ∧
    NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) final.memory <= 1
  memory : ∀ a,a < NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31) ∨
    NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 0 <= a → final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem normalizeChain_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (h : Core original j q initial)
    (hPositive : 0 < NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory) :
    ∃ ticks final,ChainExecution [program normalizeAssignments,NLAVectorNormalizationProgram.normalizationProgram]
      initial ticks final ∧ ticks <= 79*original.indices 0+112 ∧ NormalizeResult original j q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let D:=NLALocalIterationLowNumeratorLayout.normalized d r F
  let a:=run normalizeAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct normalizeAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hc,hs,hstride,hd⟩:=normalize_values (h.output_pc 0)
  have hmA : a.memory=initial.memory:=run_memory normalizeAssignments {initial with pc:=0}
  obtain ⟨tg,g,heG,hhG,_,htG,hG⟩:=NLAVectorNormalizationRoot.normalizationProgram_correct d R 1 D {a with pc:=0}
    rfl hc hs hstride hd (by decide) (Or.inr (by dsimp [D,NLALocalIterationLowNumeratorLayout.normalized];omega))
    (by simpa only [hmA] using hPositive)
  have hg : Core original j q g:=ha.transfer (fun i hi=>hG.indices i (by have h:=protected_high i hi;omega))
  have hResult : NormalizeResult original j q initial g := by
    refine ⟨hg,hG.first_positive,hG.second_positive,hG.scale_positive,?_,hG.squared_window,?_,?_,?_⟩
    · intro i
      simpa only [Nat.one_mul,hmA] using hG.words i.val i.isLt
    · intro x hx
      exact (hG.memory x hx).trans (congrFun hmA x)
    · intro i hi
      exact (hG.indices i (by unfold Outside at hi;omega)).trans
        (setup_high normalizeAssignments (by simp [setups]) {initial with pc:=0} i (by unfold Outside at hi;omega))
    · intro i hi
      exact (hG.reals i (by omega)).trans (congrFun (run_reals normalizeAssignments {initial with pc:=0}) i)
  let ticks:=4+1+(tg+1+0)
  have ht : ticks <= 79*original.indices 0+112 := by
    change tg <= 79*d+106 at htG
    dsimp [ticks,d] at *
    omega
  exact ⟨ticks,g,.cons _ _ initial a g 4 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

structure SquareResult (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop extends Core original j q final where
  value : final.registers 64=NLAVectorSquaredSumProgram.value (original.indices 0) 1
    (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory
  first_factor : final.registers 70=initial.registers 70
  second_factor : final.registers 78=initial.registers 78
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
  let D:=NLALocalIterationLowNumeratorLayout.normalized d r F
  let a:=run squareAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct squareAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hc,hs,hstride⟩:=square_values (h.output_pc 0)
  have hmA : a.memory=initial.memory:=run_memory squareAssignments {initial with pc:=0}
  have hInput : NLAVectorSquaredSumData.Inputs d D 1 {a with pc:=0}:=⟨hc,hs,hstride⟩
  obtain ⟨g,heG,hhG,_,hG⟩:=NLAVectorSquaredSumLoop.squaredSumProgram_correct d D 1 {a with pc:=0} rfl hInput
  have hg : Core original j q g:=ha.transfer (fun i hi=>hG.indices i (by have h:=protected_high i hi;omega))
  have h70 : g.registers 70=initial.registers 70:=
    (hG.reals _ (Or.inr (by decide))).trans (congrFun (run_reals squareAssignments {initial with pc:=0}) 70)
  have h78 : g.registers 78=initial.registers 78:=
    (hG.reals _ (Or.inr (by decide))).trans (congrFun (run_reals squareAssignments {initial with pc:=0}) 78)
  have hResult : SquareResult original j q initial g := by
    refine ⟨hg,?_,h70,h78,hG.memory.trans hmA,?_,?_⟩
    · simpa only [hmA] using hG.sum
    · intro i hi
      exact (hG.indices i (by unfold Outside at hi;omega)).trans
        (setup_high squareAssignments (by simp [setups]) {initial with pc:=0} i (by unfold Outside at hi;omega))
    · intro i hi
      exact (hG.reals i (by omega)).trans (congrFun (run_reals squareAssignments {initial with pc:=0}) i)
  let ticks:=3+1+(7+10*d+1+0)
  have ht : ticks <= 10*original.indices 0+12 := by dsimp [ticks,d];omega
  exact ⟨ticks,g,.cons _ _ initial a g 3 _ heA hhA
    (.cons _ [] a g g (7+10*d) 0 heG hhG (.nil g)),ht,hResult⟩

end NLALocalIterationLowNumeratorNormalizeCalls
end
