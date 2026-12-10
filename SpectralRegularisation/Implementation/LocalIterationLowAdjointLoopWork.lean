module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointRowExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointPrefixWork

@[expose] public section

/-! Actual counted rectangular column loop. Each gather/conjugate trace
and the complete output-prefix invariant are constructed internally. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointLoop
open DeterministicSpectralRegularisation
open NLALocalIterationLowAdjointProgram NLALocalIterationLowAdjointData
open NLALocalIterationLowAdjointCache NLALocalIterationLowAdjointPrefix
open NLALocalIterationMixedMomentLoopCode NLALocalIterationLowAdjointRowExecution

theorem loop_correct (rows cols S T D : ℕ) (initial s : MachineState) (hpc : s.pc=0)
    (hc : Cache rows cols S T D 0 s) (hp : Prefix rows cols S T D 0 initial s)
    (hs : S+2*(rows*cols)+2*cols <= T) (hb : T+2*rows <= D) :
    ∃ ticks final,execute loopProgram ticks s=some final ∧ Halted loopProgram final ∧
      ticks <= cols*(bodyBound rows+2)+1 ∧
      Cache rows cols S T D cols final ∧ Prefix rows cols S T D cols initial final := by
  let Inv : ℕ → MachineState → Prop:=fun j u=>
    Cache rows cols S T D j u ∧ Prefix rows cols S T D j initial u
  have hBody : ∀ (j : ℕ) (u : MachineState),j < cols → u.pc=0 → u.indices 119055=j →
      u.indices 119051=cols → u.indices 119091=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧ ticks <= bodyBound rows ∧
        loopProgram[next.pc]?=some (.indexAdd 119055 119055 119091 0) ∧
        next.indices 119055=j ∧ next.indices 119051=cols ∧ next.indices 119091=1 ∧
        Inv (j+1) (countedLoopBump next 119055 119091 0) := by
    intro j u hj _ hJ _ _ hInv
    obtain ⟨hCache,hPrefix⟩:=hInv
    have hCache0 : Cache rows cols S T D j {u with pc:=0}:=by exact {hCache with}
    obtain ⟨ticks,raw,he,hh,hBound,hr⟩:=row_correct rows cols S T D j {u with pc:=0}
      rfl hCache0 hj hs hb
    let next:=relocateState 1 raw
    obtain ⟨heB,hFetch⟩:=kernel_execute 119055 119051 119091 bodyProgram {u with pc:=1} raw rfl ticks he hh
    have hR : RowResult rows cols S T D j u next:=by exact {hr with}
    have hCacheNext:=Cache.transfer hCache hR.protected_indices
    have hPrefixNext:=prefix_after_row hPrefix hj hs hb hR
    refine ⟨ticks,next,heB,hBound,hFetch,?_,hCacheNext.cols,hCacheNext.one,
      cache_bump hCacheNext,prefix_bump hPrefixNext⟩
    exact (hR.protected_indices _ (by unfold Protected;decide)).trans hJ
  obtain ⟨ticks,final,he,hFinalPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram
    119055 119051 119091 0 1 (bodyProgram.length+1) cols (bodyBound rows) (by decide) (by decide)
    (guard_at _ _ _ _) Inv hBody cols 0 s (by omega) hpc hc.counter hc.cols hc.one ⟨hc,hp⟩
  refine ⟨ticks,final,he,code_halted _ _ _ _ final hFinalPC,ht,?_,?_⟩
  · exact {hInv.1 with}
  · exact {hInv.2 with}

end NLALocalIterationLowAdjointLoop
end
