module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionStepWork

@[expose] public section

/-! Complete actual positive-flag scan. The active count and ordered
embedding are outputs of the loop; zero rank and zero width are included. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionLoop
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCompactionData NLALocalIterationLowNumeratorCompactionState
open NLALocalIterationLowNumeratorCompactionProgram

theorem loopProgram_correct (original input initial : MachineState) (hp : initial.pc=0)
    (hOld : Prefix original input 0 0 initial) :
    ∃ ticks final q,execute loopProgram ticks initial=some final ∧ Halted loopProgram final ∧
      ticks <= original.indices 1*(bodyClock (original.indices 0) (original.indices 1)+2)+1 ∧
      Prefix original input (original.indices 1) q final := by
  let Inv : ℕ → MachineState → Prop:=fun j s=>∃ q,Prefix original input j q s
  have hBody : ∀ (j : ℕ) (u : MachineState),j < original.indices 1 → u.pc=0 → u.indices 119140=j →
      u.indices 119001=original.indices 1 → u.indices 119094=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧
        ticks <= bodyClock (original.indices 0) (original.indices 1) ∧
        loopProgram[next.pc]?=some (.indexAdd 119140 119140 119094 0) ∧
        next.indices 119140=j ∧ next.indices 119001=original.indices 1 ∧ next.indices 119094=1 ∧
        Inv (j+1) (countedLoopBump next 119140 119094 0) := by
    intro j u hj _ _ _ _ hInv
    obtain ⟨q,hq⟩:=hInv
    obtain ⟨ticks,raw,q',he,hh,ht,hResult⟩:=NLALocalIterationLowNumeratorCompactionBodyExecution.bodyProgram_correct
      original {u with pc:=0} j q rfl (cache_pc hq.cache 0) hj
    have hNext:=NLALocalIterationLowNumeratorCompactionStep.step (prefix_pc hq 0) hResult hj 0
    let next:=relocateState 1 raw
    obtain ⟨heLoop,hFetch⟩:=NLALocalIterationMixedMomentLoopCode.kernel_execute 119140 119001 119094 bodyProgram
      {u with pc:=1} raw rfl ticks he hh
    have hCache : Cache original j q' next:=cache_pc hResult.cache (1+raw.pc)
    exact ⟨ticks,next,heLoop,ht,hFetch,hCache.scan,hCache.width,hCache.one,q',hNext⟩
  obtain ⟨ticks,final,he,hPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram 119140 119001 119094
    0 1 (bodyProgram.length+1) (original.indices 1) (bodyClock (original.indices 0) (original.indices 1))
    (by decide) (by decide) (NLALocalIterationMixedMomentLoopCode.guard_at _ _ _ _) Inv hBody
    (original.indices 1) 0 initial (by omega) hp hOld.cache.scan hOld.cache.width hOld.cache.one ⟨0,hOld⟩
  obtain ⟨q,hq⟩:=hInv
  exact ⟨ticks,final,q,he,NLALocalIterationMixedMomentLoopCode.code_halted _ _ _ _ final hPC,ht,prefix_pc hq final.pc⟩

end NLALocalIterationLowNumeratorCompactionLoop
end
