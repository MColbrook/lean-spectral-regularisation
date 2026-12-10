module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGatherFoldWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSPreparationTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherCall NLAStructuredInverseDFSGatherSteps NLAStructuredInverseDFSGatherFold

theorem preparationClock_eq (n w : ℕ) : 38+(steps.map (stepClock n w)).sum = preparationClock n w := by
  simp [steps,stepClock,preparationClock] <;> ring

/-- The actual fixed layout and six-gather schedule needs no prepared cache
or matrix-block input. Every returned view reads the original ordinary arrays. -/
theorem preparation_trace (N n w base : ℕ) (hSize : N = n+n) (s : MachineState) (h : CoreInputs N n w base s) :
    ∃ ticks final, ChainExecution preparationSources s ticks final ∧ ticks ≤ preparationClock n w ∧
      (∀ step ∈ steps, readRect final.memory (stepDestination N n w base step) (stepRows n w step) n =
        stridedRect s.memory (stepSource N n w base step) (stepRows n w step) N n) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < inputEnd N w base ∨ firstBase N n w base ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6012 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ready,heL,hCache,hmL,hrL,hiCoreL,hiL⟩ := layout_trace N n w base s
    h.dimension h.half h.width h.base_eq h.zero h.two
  have hCore : CoreInputs N n w base ready := CoreInputs.transfer N n w base h hiCoreL
  obtain ⟨t,final,heG,ht,hValues,hCoreF,hCacheF,hmG,hiCoreG,hiG,hrG⟩ :=
    gather_fold N n w base hSize steps (steps_ordered N n w base) ready hCore hCache
  rw [hmL] at hValues
  refine ⟨38+t,final,?_,?_,hValues,hCoreF,hCacheF,?_,?_,?_,?_⟩
  · have hAll := NLAMatrixLinearForms.chainExecution_append heL heG
    simpa only [preparationSources,steps_sources] using hAll
  · rw [←preparationClock_eq]
    omega
  · intro x hx
    apply (hmG x ?_).trans (congrFun hmL x)
    intro step hStep
    have hBounds := step_destination_bounds N n w base step
    rcases hx with hx|hx
    · exact Or.inl (hx.trans_le hBounds.1)
    · exact Or.inr (hBounds.2.trans hx)
  · intro i hlo hhi
    exact (hiCoreG i hlo (by omega)).trans (hiCoreL i hlo hhi)
  · intro i hi
    exact (hiG i hi).trans (hiL i hi)
  · intro i hi
    exact (hrG i hi).trans (congrFun hrL i)

theorem preparationClock_le_quadratic (n w : ℕ) (hWidth : w ≤ n) :
    preparationClock n w ≤ 320*(n*n+1) := by
  unfold preparationClock
  by_cases hn : n = 0
  · subst n
    have hw : w = 0 := by omega
    subst w
    norm_num
  · have hN : 1 ≤ n := by omega
    nlinarith

end NLAStructuredInverseDFSPreparationTrace
