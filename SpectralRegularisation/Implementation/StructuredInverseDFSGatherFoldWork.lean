module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGatherStepsWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSGatherFold
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram
  NLAStructuredInverseDFSGatherCall NLAStructuredInverseDFSPreparationModel NLAStructuredInverseDFSGatherSteps
local notation "Step" => ((Fin 2 × Fin 2) ⊕ Fin 2)

theorem gather_fold (N n w base : ℕ) (hSize : N = n+n) (code : List Step) :
    code.Pairwise (fun a b => stepDestination N n w base a+2*stepRows n w a*n ≤ stepDestination N n w base b) →
    ∀ s : MachineState, CoreInputs N n w base s → CacheValues N n w base s →
    ∃ ticks final, ChainExecution (code.flatMap stepSources) s ticks final ∧
      ticks ≤ (code.map (stepClock n w)).sum ∧
      (∀ step ∈ code, readRect final.memory (stepDestination N n w base step) (stepRows n w step) n =
        stridedRect s.memory (stepSource N n w base step) (stepRows n w step) N n) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, (∀ step ∈ code, x < stepDestination N n w base step ∨
        stepDestination N n w base step+2*stepRows n w step*n ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction code with
  | nil =>
    intro hOrdered s hCore hCache
    exact ⟨0,s,ChainExecution.nil s,by simp,by simp,hCore,hCache,by intros;rfl,by intros;rfl,by intros;rfl,by intros;rfl⟩
  | cons head tail ih =>
    intro hOrdered s hCore hCache
    obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hOrdered
    obtain ⟨t1,middle,he1,ht1,hValue1,hCore1,hCache1,hm1,hiCore1,hi1,hr1⟩ :=
      step_trace N n w base hSize head s hCore hCache
    obtain ⟨t2,final,he2,ht2,hValues2,hCore2,hCache2,hm2,hiCore2,hi2,hr2⟩ := ih hTail middle hCore1 hCache1
    have hInputLow (x : ℕ) (hx : x < inputEnd N w base) : middle.memory x = s.memory x :=
      hm1 x (Or.inl (hx.trans_le (step_destination_bounds N n w base head).1))
    have hHeadLow (x : ℕ) (hx : x < stepDestination N n w base head+2*stepRows n w head*n) :
        final.memory x = middle.memory x := by
      apply hm2 x
      intro step hStep
      exact Or.inl (hx.trans_le (hNext step hStep))
    have hHeadRead := NLASkinnyDenseSetup.readRect_low_frame middle.memory final.memory
      (stepDestination N n w base head) (stepRows n w head) n
      (stepDestination N n w base head+2*stepRows n w head*n) le_rfl hHeadLow
    refine ⟨t1+t2,final,?_,?_,?_,hCore2,hCache2,?_,?_,?_,?_⟩
    · simpa only [List.flatMap_cons] using NLAMatrixLinearForms.chainExecution_append he1 he2
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add ht1 ht2
    · intro step hStep
      rcases List.mem_cons.mp hStep with hHead|hRest
      · subst step
        exact hHeadRead.trans hValue1
      · have hValue := hValues2 step hRest
        have hSource := strided_low_frame s.memory middle.memory (stepSource N n w base step)
          (stepRows n w step) N n (inputEnd N w base) (by omega)
          (step_source_span N n w base hSize step) hInputLow
        exact hValue.trans hSource
    · intro x hx
      exact (hm2 x (by intro step hStep;exact hx step (List.mem_cons_of_mem head hStep))).trans
        (hm1 x (hx head (by simp)))
    · intro i hlo hhi;exact (hiCore2 i hlo hhi).trans (hiCore1 i hlo hhi)
    · intro i hi;exact (hi2 i hi).trans (hi1 i hi)
    · intro i hi;exact (hr2 i hi).trans (hr1 i hi)

end NLAStructuredInverseDFSGatherFold
