module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateDataWork

@[expose] public section

/-! Every conjugated coefficient is constructed by an actual fixed
kernel execution. The attributed counted-loop rule charges all guards
and increments and is applied to an internally proved finite invariant. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentConjugateLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationMixedMomentConjugateData NLALocalIterationMixedMomentLoopCode

theorem conjugateProgram_correct (count source output : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hc : Cache count source output initial) (hCounter : initial.indices 116070=0)
    (hs : source+2*count ≤ output) :
    ∃ ticks final,execute conjugateProgram ticks initial=some final ∧ Halted conjugateProgram final ∧
      ticks ≤ 37*count+1 ∧ Result count source output initial final := by
  let Inv : ℕ → MachineState → Prop:=fun j t=>Cache count source output t ∧ Prefix source output j initial t
  have hBody : ∀ (j : ℕ) (s : MachineState),j<count → s.pc=0 → s.indices 116070=j →
      s.indices 116060=count → s.indices 116091=1 → Inv j s →
      ∃ ticks next,execute conjugateProgram ticks {s with pc:=1}=some next ∧ ticks ≤ 35 ∧
        conjugateProgram[next.pc]?=some (.indexAdd 116070 116070 116091 0) ∧
        next.indices 116070=j ∧ next.indices 116060=count ∧ next.indices 116091=1 ∧
        Inv (j+1) (countedLoopBump next 116070 116091 0) := by
    intro j s hj _ hJ _ _ hInv
    obtain ⟨hCache,hPrefix⟩:=hInv
    have hInputs : NLALocalIterationMixedMomentConjugateStep.Inputs source output j {s with pc:=0}:=
      ⟨hCache.source,hCache.output,hJ,hCache.zero,hCache.one,hCache.two⟩
    obtain ⟨raw,he,hh,_,hr⟩:=NLALocalIterationMixedMomentConjugateStep.step_correct
      source output j {s with pc:=0} rfl hInputs (by omega)
    let next:=relocateState 1 raw
    obtain ⟨heB,hFetch⟩:=kernel_execute 116070 116060 116091
      NLALocalIterationMixedMomentConjugateStep.stepProgram {s with pc:=1} raw rfl 35 he hh
    have hResult : NLALocalIterationMixedMomentConjugateStep.Result source output j s next:=by exact {hr with}
    have hCacheNext:=cache_step hCache hResult
    have hPrefixNext:=prefix_step hPrefix hj hs hResult
    refine ⟨35,next,heB,le_rfl,hFetch,?_,hCacheNext.count,hCacheNext.one,cache_bump hCacheNext,prefix_bump hPrefixNext⟩
    exact (hResult.indices _ (by decide) (by decide)).trans hJ
  obtain ⟨ticks,final,he,hp,_,_,_,hInv,ht⟩:=countedLoop_execution_at conjugateProgram
    116070 116060 116091 0 1 (NLALocalIterationMixedMomentConjugateStep.stepProgram.length+1) count 35
    (by decide) (by decide) (guard_at _ _ _ _) Inv hBody count 0 initial (by omega) hpc hCounter hc.count hc.one
    ⟨hc,prefix_zero source output initial⟩
  refine ⟨ticks,final,he,code_halted _ _ _ _ final hp,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.mul_comm] using ht
  · exact hInv.2.words
  · exact hInv.2.memory
  · exact hInv.2.indices
  · exact hInv.2.registers

end NLALocalIterationMixedMomentConjugateLoop
end
