module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleRowWork
public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScalePrefixWork

@[expose] public section

/-! Actual counted coefficient-normalization loop. Each local flag sign
is derived from its original nonnegative flag and the preserved prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleLoop
open DeterministicSpectralRegularisation
open NLALocalIterationLowProjectionScaleProgram NLALocalIterationLowProjectionScaleData
open NLALocalIterationLowProjectionScaleCache NLALocalIterationLowProjectionScalePrefix
open NLALocalIterationMixedMomentLoopCode NLALocalIterationLowProjectionScaleRow

theorem loop_correct (count norms P : ℕ) (initial s : MachineState) (hpc : s.pc=0)
    (hc : Cache count norms P 0 s) (hp : Prefix count norms P 0 initial s)
    (hs : norms+count <= P) (hFlags : ∀ j : Fin count,0 <= initial.memory (norms+j.val)) :
    ∃ ticks final,execute loopProgram ticks s=some final ∧ Halted loopProgram final ∧
      ticks <= 42*count+1 ∧ Cache count norms P count final ∧ Prefix count norms P count initial final := by
  let Inv : ℕ → MachineState → Prop:=fun j u=>
    Cache count norms P j u ∧ Prefix count norms P j initial u
  have hBody : ∀ (j : ℕ) (u : MachineState),j < count → u.pc=0 → u.indices 119073=j →
      u.indices 119070=count → u.indices 119091=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧ ticks <= 40 ∧
        loopProgram[next.pc]?=some (.indexAdd 119073 119073 119091 0) ∧
        next.indices 119073=j ∧ next.indices 119070=count ∧ next.indices 119091=1 ∧
        Inv (j+1) (countedLoopBump next 119073 119091 0) := by
    intro j u hj _ hJ _ _ hInv
    obtain ⟨hCache,hPrefix⟩:=hInv
    have hCache0 : Cache count norms P j {u with pc:=0}:=by exact {hCache with}
    have hNonnegative : 0 <= u.memory (norms+j) := by
      rw [hPrefix.memory (norms+j) (Or.inl (by omega))]
      exact hFlags ⟨j,hj⟩
    obtain ⟨ticks,raw,he,hh,hBound,hr⟩:=row_correct count norms P j {u with pc:=0} rfl hCache0 hNonnegative
    let next:=relocateState 1 raw
    obtain ⟨heB,hFetch⟩:=kernel_execute 119073 119070 119091 bodyProgram {u with pc:=1} raw rfl ticks he hh
    have hR : RowResult norms P j u next:=by exact {hr with}
    have hCacheNext:=Cache.transfer hCache hR.protected_indices
    have hPrefixNext:=prefix_after_row hPrefix hj hs hR
    refine ⟨ticks,next,heB,hBound,hFetch,?_,hCacheNext.count_eq,hCacheNext.one,
      cache_bump hCacheNext,prefix_bump hPrefixNext⟩
    exact (hR.protected_indices _ (by unfold Protected;decide)).trans hJ
  obtain ⟨ticks,final,he,hFinalPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram
    119073 119070 119091 0 1 (bodyProgram.length+1) count 40 (by decide) (by decide)
    (guard_at _ _ _ _) Inv hBody count 0 s (by omega) hpc hc.counter hc.count_eq hc.one ⟨hc,hp⟩
  refine ⟨ticks,final,he,code_halted _ _ _ _ final hFinalPC,?_,?_,?_⟩
  · simpa only [Nat.mul_comm] using ht
  · exact {hInv.1 with}
  · exact {hInv.2 with}

end NLALocalIterationLowProjectionScaleLoop
end
