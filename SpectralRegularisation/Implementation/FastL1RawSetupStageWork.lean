module

public import SpectralRegularisation.Implementation.FastL1RawDataWork
public import SpectralRegularisation.Implementation.FastL1RawComponentCallerWork

@[expose] public section

/-! From the raw entry state, compute every layout/depth/cache field and
the attained-distance array by actual code. Arbitrary scratch contents
are allowed; the sole heap premise is the original source span. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawSetupStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1RawProgram NLAFastL1RawData NLAFastL1RawComponentCaller

theorem setup_stage_correct (s : MachineState) (hp : s.pc=0) (hn : 2 ≤ s.indices 0)
    (hSpan : s.indices 114001+2*s.indices 0 ≤ s.indices 31) :
    ∃ ticks final,execute rawProgram ticks s=some final ∧ final.pc=75 ∧
      Cached (s.indices 0) (s.indices 114001) (s.indices 31) s final ∧
      NLAFastL1PhaseData.Params (s.indices 0) (s.indices 114001) (s.indices 31) (Nat.clog 2 (s.indices 0)) final ∧
      s.indices 0 ≤ 2^(Nat.clog 2 (s.indices 0)) ∧ 2^(Nat.clog 2 (s.indices 0)) ≤ 2*s.indices 0 ∧
      (∀ q,q<s.indices 0 → ∃ j,j<s.indices 0 ∧ j≠q ∧
        final.memory (s.indices 31+q)=NLAFastL1Nearest.distance s.memory (s.indices 114001) q j) ∧
      Frame (s.indices 0) (s.indices 31) s final ∧ ticks ≤ 20*s.indices 0+3*Nat.clog 2 (s.indices 0)+51 := by
  let n:=s.indices 0
  let source:=s.indices 114001
  let output:=s.indices 31
  let D:=Nat.clog 2 n
  let head:=run setupAssignments s
  have hHeadPC : head.pc=rawHeader.length:=by simp [head,run_pc,setupAssignments,hp,header_length]
  obtain ⟨p,hPower,hPowerFetch,hDepth,hP,hSize,hPositive,hUpper,hPowerMem,hPowerReal,hPowerI⟩:=
    power_in_caller rawHeader afterPower (.copy 0 0 44) n head hHeadPC (setup_input s)
  rw [←power_embed] at hPower hPowerFetch
  have hPowerReturn:=return_execute 44 p hPowerFetch
  let ready : MachineState:={p with pc:=44}
  have hCachedP : Cached n source output s ready:=cached_frame (setup_cached s) (by
    intro r hr
    exact hPowerI r (by unfold CacheKey at hr;omega))
  have hReadyMemory : ready.memory=s.memory:=hPowerMem.trans (run_memory setupAssignments s)
  have hReadyPC : ready.pc=beforeSeed.length:=by simp [ready,beforeSeed_length]
  obtain ⟨ts,result,hSeed,hSeedFetch,hSeeds,hAttained,hSeedOutside,hSeedI,hSeedR,hts⟩:=
    seed_in_caller beforeSeed afterSeed (.copy 0 0 75) n source output ready hReadyPC hn
      hCachedP.count hCachedP.source_ptr hCachedP.output_base (Or.inr hSpan)
  rw [←seed_embed] at hSeed hSeedFetch
  have hSeedReturn:=return_execute 75 result hSeedFetch
  let final : MachineState:={result with pc:=75}
  have hCachedF : Cached n source output s final:=cached_frame hCachedP (by
    intro r hr
    exact hSeedI r (by unfold CacheKey at hr;omega))
  have hPowerF : final.indices 114381=2^D:=(hSeedI 114381 (by decide)).trans hP
  have hDepthF : final.indices 114382=D:=(hSeedI 114382 (by decide)).trans hDepth
  have hSizePure : n ≤ 2^D:=by simpa only [hP] using hSize
  have hUpperPure : 2^D ≤ 2*n:=by
    have hMax : max 1 n=n:=Nat.max_eq_right (by omega)
    have hLt : 2^D<2*n:=by simpa only [hP,hMax,D] using hUpper
    exact Nat.le_of_lt hLt
  have hFrame : Frame n output s final:=by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact (hSeedOutside x (by omega)).trans (congrFun hReadyMemory x)
    · intro r hr
      exact (hSeedI r (by unfold ExternalIndex at hr;omega)).trans
        ((hPowerI r (by unfold ExternalIndex at hr;omega)).trans (setup_index_frame s r hr.2.2))
    · intro r hr
      exact (hSeedR r (by omega)).trans ((congrFun hPowerReal r).trans (congrFun (run_reals setupAssignments s) r))
  have hTime : 21+(3*D+20)+1+ts+1 ≤ 20*n+3*D+51:=by omega
  refine ⟨21+(3*D+20)+1+ts+1,final,?_,rfl,hCachedF,cached_layout hCachedF hPowerF hDepthF,hSizePure,hUpperPure,?_,hFrame,by simpa only [n,D] using hTime⟩
  · rw [show 21+(3*D+20)+1+ts+1=21+((3*D+20)+(1+(ts+1))) by omega,
      execute_add,setup_execute s hp,Option.bind_some,execute_add,hPower,Option.bind_some,
      execute_add,hPowerReturn,Option.bind_some,execute_add,hSeed,Option.bind_some]
    exact hSeedReturn
  · intro q hq
    simpa only [hReadyMemory] using hAttained q hq

end NLAFastL1RawSetupStage
end
