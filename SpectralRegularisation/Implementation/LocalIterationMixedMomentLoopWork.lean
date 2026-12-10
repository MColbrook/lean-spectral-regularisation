module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentRowExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentPrefixWork

@[expose] public section

/-! Actual target loop. Its invariant is built from the initial words
and advanced with the proved contraction execution, without a supplied
moment accuracy, successful future trace or numerical norm value. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentLoop
open DeterministicSpectralRegularisation
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData
open NLALocalIterationMixedMomentCache NLALocalIterationMixedMomentPrefix
open NLALocalIterationMixedMomentLoopCode NLALocalIterationMixedMomentRowExecution

theorem loop_correct (initial s : MachineState) (hpc : s.pc=0)
    (hc : Cache initial 0 s) (hp : Prefix initial 0 s)
    (hC : initial.indices 15+2*(initial.indices 0*initial.indices 1) ≤ initial.indices 31)
    (hG : initial.indices 16+2*(initial.indices 0*(initial.indices 1*initial.indices 1)) ≤ initial.indices 31) :
    ∃ ticks final,execute loopProgram ticks s=some final ∧ Halted loopProgram final ∧
      ticks ≤ initial.indices 0*(bodyBound (initial.indices 1)+2)+1 ∧
      Cache initial (initial.indices 0) final ∧ Prefix initial (initial.indices 0) final := by
  let n:=initial.indices 0
  let m:=initial.indices 1
  let Inv : ℕ → MachineState → Prop:=fun j u=>Cache initial j u ∧ Prefix initial j u
  have hBody : ∀ (j : ℕ) (u : MachineState),j<n → u.pc=0 → u.indices 116016=j →
      u.indices 116000=n → u.indices 116091=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧ ticks ≤ bodyBound m ∧
        loopProgram[next.pc]?=some (.indexAdd 116016 116016 116091 0) ∧
        next.indices 116016=j ∧ next.indices 116000=n ∧ next.indices 116091=1 ∧
        Inv (j+1) (countedLoopBump next 116016 116091 0) := by
    intro j u hj _ hJ _ _ hInv
    obtain ⟨hCache,hPrefix⟩:=hInv
    have hCache0 : Cache initial j {u with pc:=0}:=by exact {hCache with}
    have hInput:=NLALocalIterationMixedMomentCache.Cache.row_inputs hCache0
    obtain ⟨ticks,raw,he,hh,hBound,hr⟩:=row_correct n m (initial.indices 15) (initial.indices 16)
      (initial.indices 31) j {u with pc:=0} rfl hInput hj hC hG
    let next:=relocateState 1 raw
    obtain ⟨heB,hFetch⟩:=kernel_execute 116016 116000 116091 bodyProgram {u with pc:=1} raw rfl ticks he hh
    have hR : RowResult n m (initial.indices 15) (initial.indices 16) (initial.indices 31) j u next:=by exact {hr with}
    have hCacheNext:=NLALocalIterationMixedMomentCache.Cache.transfer hCache hR.protected_indices
    have hPrefixNext:=prefix_after_row hPrefix hj hC hG hR
    refine ⟨ticks,next,heB,hBound,hFetch,?_,hCacheNext.targets,hCacheNext.one,
      cache_bump hCacheNext,prefix_bump hPrefixNext⟩
    exact (hR.protected_indices _ (by unfold Protected;decide)).trans hJ
  obtain ⟨ticks,final,he,hFinalPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram
    116016 116000 116091 0 1 (bodyProgram.length+1) n (bodyBound m) (by decide) (by decide)
    (guard_at _ _ _ _) Inv hBody n 0 s (by omega) hpc hc.counter hc.targets hc.one ⟨hc,hp⟩
  refine ⟨ticks,final,he,code_halted _ _ _ _ final hFinalPC,ht,?_,?_⟩
  · exact {hInv.1 with}
  · exact {hInv.2 with}

end NLALocalIterationMixedMomentLoop
end
