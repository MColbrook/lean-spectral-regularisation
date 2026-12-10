module

public import SpectralRegularisation.Implementation.RootSeedReductionOuterExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem actual_stages (s : MachineState) (hpc : s.pc=0) (hL : Layout s) :
    ∃(tOuter tClip : ℕ) (o k : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      StageRuns sources s (10+1+tOuter+1+6+1+tClip+1+9+1) (finalState s k) ∧
      10+1+tOuter+1+6+1+tClip+1+9+1 ≤ reductionClock (s.indices 0) (s.indices 18) ∧
      OuterData s o pairs ∧ NLARootSeedClipKrylov.Output (clipEntryState s o) k :=by
  obtain ⟨heCapture,hhCapture⟩:=capture_execute s hpc
  obtain ⟨tOuter,o,pairs,heO,hhO,htO,ho⟩:=outer_stage s hL
  obtain ⟨heSetup,hhSetup⟩:=clip_setup_execute (ho.cache.pc_transfer 0) rfl
  have hL0:=clip_layout s {o with pc:=0} hL
  have hLC : NLARootSeedKrylovMachine.Layout (clipEntryState s o):=
    ⟨hL0.count,hL0.hk,hL0.kw,hL0.wx,hL0.xy⟩
  obtain ⟨tClip,k,heC,hhC,htC,hc⟩:=NLARootSeedClipKrylov.clipKrylovProgram_correct (clipEntryState s o) rfl hLC
  have hCacheEntry : Cache s (clipEntryState s o):=(setup_cache (ho.cache.pc_transfer 0)).pc_transfer 0
  have hCacheK : Cache s k:=hCacheEntry.preserved (fun i hi => hc.indices i (by unfold cacheIndex at hi;omega))
  obtain ⟨heRestore,hhRestore⟩:=restore_execute (hCacheK.pc_transfer 0) rfl
  let out:=restoredState s {k with pc:=0}
  have hNil : StageRuns [] {out with pc:=0} 0 {out with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h5:=prepend_runs heRestore hhRestore hNil
  have h4:=prepend_runs heC hhC h5
  have h3:=prepend_runs heSetup hhSetup h4
  have h2:=prepend_runs heO hhO h3
  have h1:=prepend_runs heCapture hhCapture h2
  have hRuns : StageRuns sources s (10+1+tOuter+1+6+1+tClip+1+9+1) (finalState s k) :=by
    simpa only [sources,finalState,clipEntryState,shiftedFinal,List.foldr_cons,List.foldr_nil,
      Nat.add_assoc,Nat.add_zero] using h1
  have hClipTicks : tClip ≤ 220*(s.indices 0+1)^3 :=by
    simpa [clipEntryState,beforeClipState,Function.update_apply] using htC
  exact ⟨tOuter,tClip,o,k,pairs,hRuns,reduction_clock_bound _ _ _ _ htO hClipTicks,ho,hc⟩

end NLARootSeedReductionMachine
end
