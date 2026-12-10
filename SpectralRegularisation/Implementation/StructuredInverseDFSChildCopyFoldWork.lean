module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyStepsWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSChildCopyFold
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSChildCopyProgram NLAStructuredInverseDFSChildCopySteps

theorem copy_fold (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (code : List (Fin 4)) :
    code.Pairwise (fun a b => target N n w base a+2*rows n w a*cols n w a ≤ target N n w base b) →
    ∀ s : MachineState, CoreInputs N n w base s → CacheValues N n w base s →
    ∃ ticks final, ChainExecution (code.flatMap (stepSources second)) s ticks final ∧
      ticks ≤ (code.map (stepClock n w)).sum ∧
      (∀ step ∈ code, readRect final.memory (target N n w base step) (rows n w step) (cols n w step) =
        readRect s.memory (source N n w base second step) (rows n w step) (cols n w step)) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, (∀ step ∈ code, x < target N n w base step ∨
        target N n w base step+2*rows n w step*cols n w step ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  induction code with
  | nil =>
    intro hOrdered s hCore hCache
    exact ⟨0,s,ChainExecution.nil s,by simp,by simp,hCore,hCache,by intros;rfl,by intros;rfl,by intros;rfl,by intros;rfl⟩
  | cons head tail ih =>
    intro hOrdered s hCore hCache
    obtain ⟨hNext,hTail⟩ := List.pairwise_cons.mp hOrdered
    obtain ⟨t1,middle,he1,ht1,hValue1,hCore1,hCache1,hm1,hiCore1,hi1,hr1⟩ :=
      copy_step_trace N n w base hSize second head s hCore hCache
    obtain ⟨t2,final,he2,ht2,hValues2,hCore2,hCache2,hm2,hiCore2,hi2,hr2⟩ := ih hTail middle hCore1 hCache1
    have hInputLow (x : ℕ) (hx : x < NLAStructuredInverseDFSLayout.childBase N n w base) : middle.memory x=s.memory x :=
      hm1 x (Or.inl (hx.trans_le (target_bounds N n w base head).1))
    have hHeadLow (x : ℕ) (hx : x < target N n w base head+2*rows n w head*cols n w head) :
        final.memory x=middle.memory x := by
      apply hm2 x
      intro step hStep
      exact Or.inl (hx.trans_le (hNext step hStep))
    have hHeadRead := NLASkinnyDenseSetup.readRect_low_frame middle.memory final.memory
      (target N n w base head) (rows n w head) (cols n w head)
      (target N n w base head+2*rows n w head*cols n w head) le_rfl hHeadLow
    refine ⟨t1+t2,final,?_,?_,?_,hCore2,hCache2,?_,?_,?_,?_⟩
    · simpa only [List.flatMap_cons] using NLAMatrixLinearForms.chainExecution_append he1 he2
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add ht1 ht2
    · intro step hStep
      rcases List.mem_cons.mp hStep with hHead|hRest
      · subst step
        exact hHeadRead.trans hValue1
      · have hValue := hValues2 step hRest
        have hSource := NLASkinnyDenseSetup.readRect_low_frame s.memory middle.memory
          (source N n w base second step) (rows n w step) (cols n w step) (NLAStructuredInverseDFSLayout.childBase N n w base)
          (source_before_child N n w base hSize second step) hInputLow
        exact hValue.trans hSource
    · intro x hx
      exact (hm2 x (by intro step hStep;exact hx step (List.mem_cons_of_mem head hStep))).trans
        (hm1 x (hx head (by simp)))
    · intro i hlo hhi;exact (hiCore2 i hlo hhi).trans (hiCore1 i hlo hhi)
    · intro i hi;exact (hi2 i hi).trans (hi1 i hi)
    · intro i hi;exact (hr2 i hi).trans (hr1 i hi)

theorem child_copy_trace (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (sources second) s ticks final ∧ ticks ≤ copyClock n w ∧
      (∀ step ∈ steps, readRect final.memory (target N n w base step) (rows n w step) (cols n w step) =
        readRect s.memory (source N n w base second step) (rows n w step) (cols n w step)) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < NLAStructuredInverseDFSLayout.childBase N n w base ∨ inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base) ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,final,he,ht,hValues,hCoreF,hCacheF,hm,hiCore,hi,hr⟩ :=
    copy_fold N n w base hSize second steps (targets_ordered N n w base) s hCore hCache
  refine ⟨ticks,final,he,by simpa only [copyClock_eq] using ht,hValues,hCoreF,hCacheF,?_,hiCore,hi,hr⟩
  intro x hx
  apply hm x
  intro step hStep
  have hBounds := target_bounds N n w base step
  rcases hx with hx|hx
  · exact Or.inl (hx.trans_le hBounds.1)
  · exact Or.inr (hBounds.2.trans hx)

end NLAStructuredInverseDFSChildCopyFold
