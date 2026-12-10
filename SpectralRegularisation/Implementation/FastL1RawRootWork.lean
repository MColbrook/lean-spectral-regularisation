module

public import SpectralRegularisation.Implementation.FastL1RawSetupStageWork
public import SpectralRegularisation.Implementation.FastL1RawPhaseStepWork
public import SpectralRegularisation.Implementation.FastL1RawClockWork
public import SpectralRegularisation.Implementation.FastL1GapResultMathWork

@[expose] public section

/-! Complete raw nearest-l1 estimator. All four physical phases consume
the generated history of ordinary raw source words. Equal coordinates,
self exclusion and original labels are retained. There is no supplied
sort/scene/tree/rank/nearest-neighbor/clock premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Nearest
  NLAFastL1RawProgram NLAFastL1RawData NLAFastL1RawSetupStage NLAFastL1RawPhaseStep
  NLAFastL1RawClock NLAFastL1GapResultMath

theorem rawProgram_correct (s : MachineState) (hp : s.pc=0) (hn : 2 ≤ s.indices 0)
    (hSpan : s.indices 114001+2*s.indices 0 ≤ s.indices 31) :
    ∃ ticks final,execute rawProgram ticks s=some final ∧ Halted rawProgram final ∧
      ticks ≤ 5000*(s.indices 0+1)*(Nat.clog 2 (s.indices 0+1)+1) ∧
      final.indices 114300=s.indices 31 ∧ final.indices 31=s.indices 31+128*s.indices 0 ∧
      (∀ q,q<s.indices 0 → final.memory (final.indices 114300+q)=gap (s.indices 0) s.memory (s.indices 114001) q) ∧
      (∀ x,x<s.indices 31 ∨ final.indices 31 ≤ x → final.memory x=s.memory x) ∧
      (∀ r,r≠31 → (r<114300 ∨ 115000 ≤ r) → final.indices r=s.indices r) ∧
      (∀ r,24 ≤ r → final.registers r=s.registers r) := by
  let n:=s.indices 0
  let source:=s.indices 114001
  let output:=s.indices 31
  let D:=Nat.clog 2 n
  obtain ⟨t0,z0,he0,hpc0,hc0,hl0,hSize,hPower,hAttained,hf0,ht0⟩:=setup_stage_correct s hp hn hSpan
  obtain ⟨t1,z1,he1,hpc1,hc1,hl1,hr1,hf1,ht1⟩:=phase_step_correct false false n source output D s z0
    hpc0 hc0 hl0 hSize hPower hSpan (frame_source hf0 hSpan)
  have hf01:=frame_trans hf0 hf1
  obtain ⟨t2,z2,he2,hpc2,hc2,hl2,hr2,hf2,ht2⟩:=phase_step_correct true false n source output D s z1
    hpc1 hc1 hl1 hSize hPower hSpan (frame_source hf01 hSpan)
  have hf02:=frame_trans hf01 hf2
  obtain ⟨t3,z3,he3,hpc3,hc3,hl3,hr3,hf3,ht3⟩:=phase_step_correct false true n source output D s z2
    hpc2 hc2 hl2 hSize hPower hSpan (frame_source hf02 hSpan)
  have hf03:=frame_trans hf02 hf3
  obtain ⟨t4,z4,he4,hpc4,hc4,hl4,hr4,hf4,ht4⟩:=phase_step_correct true true n source output D s z3
    hpc3 hc3 hl3 hSize hPower hSpan (frame_source hf03 hSpan)
  have hf04:=frame_trans hf03 hf4
  have hGap:=four_sweeps_exact n hn source s.memory
    (fun q=>z0.memory (output+q)) (fun q=>z1.memory (output+q)) (fun q=>z2.memory (output+q))
    (fun q=>z3.memory (output+q)) (fun q=>z4.memory (output+q)) hAttained hr1 hr2 hr3 hr4
  let final:=run returnAssignments z4
  have hFinish : execute rawProgram 7 z4=some final:=finish_execute z4 hpc4
  have hFinalPC : final.pc=2118:=by simp [final,run_pc,returnAssignments,hpc4,phaseNext]
  have hFinalMemory : final.memory=z4.memory:=run_memory returnAssignments z4
  have hFinalReals : final.registers=z4.registers:=run_reals returnAssignments z4
  obtain ⟨hFront,hOutput,hLow⟩:=return_values n source output s z4 hc4
  let total:=t0+t1+t2+t3+t4+7
  have hClock0 : t0 ≤ 20*n+3*D+51:=by simpa only [n,D] using ht0
  have hClockInput : total ≤ 20*n+3*D+51+4*(1000*(n+1)*(D+1)+1)+7:=by dsimp only [total];omega
  have hClock : total ≤ 5000*(n+1)*(Nat.clog 2 (n+1)+1):=
    controller_clock_bound n D total (Nat.clog_mono_right 2 (by omega)) hClockInput
  refine ⟨total,final,?_,halted final hFinalPC,hClock,hOutput,hFront,?_,?_,?_,?_⟩
  · rw [show total=t0+(t1+(t2+(t3+(t4+7)))) by dsimp only [total];omega,
      execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some,
      execute_add,he3,Option.bind_some,execute_add,he4,Option.bind_some]
    exact hFinish
  · intro q hq
    rw [hOutput,hFinalMemory]
    exact hGap q hq
  · intro x hx
    rw [hFront] at hx
    exact (congrFun hFinalMemory x).trans (hf04.memory x hx)
  · intro r hNotFront hRange
    by_cases hSmall : r<5
    · exact hLow r hSmall
    · have hExternal : ExternalIndex r:=⟨by omega,hNotFront,hRange⟩
      exact (return_index_frame z4 r hExternal).trans (hf04.indices r hExternal)
  · intro r hr
    exact (congrFun hFinalReals r).trans (hf04.registers r hr)

end NLAFastL1RawRoot
end
