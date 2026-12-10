module

public import SpectralRegularisation.Implementation.RootPhaseParametersFloorWork
public import SpectralRegularisation.Implementation.RootPhaseParametersCeilingWork
public import SpectralRegularisation.Implementation.RootPhaseParametersPrefixWork

@[expose] public section

/-! Bounded execution from raw dimension/depth, with exact component
clocks. No supplied trace, floor, power table, or clock certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersRuntime
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram NLARootPhaseParametersCache
  NLARootPhaseParametersStages NLARootPhaseParameters
  NLARootPhaseParametersPrefix

theorem floor_from_setup {initial state : MachineState} (u v m : ℕ)
    (hp : state.pc=address 5) (h : Cache initial state)
    (hu : state.indices 107802=u) (hv : state.indices 107803=v)
    (hm : state.indices 107700=1) (hk : state.indices 107710=1)
    (hpos : 1 ≤ m) (hupper : m ≤ initial.indices 0)
    (hfeasible : m^v ≤ (initial.indices 0)^u)
    (hnext : (initial.indices 0)^u < (m+1)^v)
    (huBound : u ≤ 947) (hvBound : v ≤ 1000) :
    ∃ ticks after,execute phaseProgram ticks state=some after ∧ after.pc=address 11 ∧
      ticks ≤ 3011*initial.indices 0+2854 ∧ Cache initial after ∧
      after.indices 107700=m ∧ after.indices 107710=1 := by
  obtain ⟨ready,hP,hpcP,hReady⟩:=floor_target_prefix u v hp h hu hv hm hk
  obtain ⟨after,hLoop,hpcA,hFinal⟩:=NLARootPhaseParametersFloor.floor_loop initial u v m
    hfeasible hnext (m-1) 1 ready (by omega) hpcP hReady
  let ticks:=3*u+13+((3*v+11)*(m-1)+3*v+6)
  refine ⟨ticks,after,?_,hpcA,?_,hFinal.cache,hFinal.m,hFinal.k⟩
  · rw [execute_add,hP,Option.bind_some]
    exact hLoop
  · have hC : (3*v+11)*(m-1)+3*v+6 ≤ (3*v+11)*m := by
      calc
        (3*v+11)*(m-1)+3*v+6 ≤ (3*v+11)*(m-1)+(3*v+11) := by omega
        _ = (3*v+11)*m := by rw [←Nat.mul_succ];congr 1;omega
    calc
      ticks ≤ (3*u+13)+(3*v+11)*m := Nat.add_le_add_left hC _
      _ ≤ 2854+3011*initial.indices 0 :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hupper)
      _ = 3011*initial.indices 0+2854 := by omega

theorem m_prefix (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0) :
    ∃ ticks after,execute phaseProgram ticks initial=some after ∧ after.pc=address 11 ∧
      ticks ≤ 3011*initial.indices 0+2866 ∧ Cache initial after ∧
      after.indices 107700=phaseM (initial.indices 0) (initial.indices 107800) ∧
      after.indices 107710=1 := by
  by_cases h0 : initial.indices 107800=0
  · obtain ⟨state,hP,hpc,hC,hU,hV,hM,hK⟩:=phase_zero_prefix initial hp h0
    have hSpec:=phaseM_zero_spec (initial.indices 0) hn
    obtain ⟨ticks,after,hA,hpcA,hBound,hCache,hMFinal,hKFinal⟩:=floor_from_setup
      947 1000 (phaseM (initial.indices 0) 0) hpc hC hU hV hM hK
      hSpec.1 hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.1 (by decide) (by decide)
    refine ⟨11+ticks,after,?_,hpcA,by omega,hCache,?_,hKFinal⟩
    · rw [execute_add,hP,Option.bind_some];exact hA
    · simpa only [h0] using hMFinal
  by_cases h1 : initial.indices 107800=1
  · obtain ⟨state,hP,hpc,hC,hU,hV,hM,hK⟩:=phase_one_prefix initial hp h1
    have hSpec:=phaseM_one_spec (initial.indices 0) hn
    obtain ⟨ticks,after,hA,hpcA,hBound,hCache,hMFinal,hKFinal⟩:=floor_from_setup
      39 50 (phaseM (initial.indices 0) 1) hpc hC hU hV hM hK
      hSpec.1 hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.1 (by decide) (by decide)
    refine ⟨12+ticks,after,?_,hpcA,by omega,hCache,?_,hKFinal⟩
    · rw [execute_add,hP,Option.bind_some];exact hA
    · simpa only [h1] using hMFinal
  · have hd : 2 ≤ initial.indices 107800 := by omega
    obtain ⟨state,hP,hpc,hC,hM,hK⟩:=terminal_prefix initial hp hd
    refine ⟨9,state,hP,hpc,by omega,hC,?_,hK⟩
    rw [phaseM_terminal _ _ hd];exact hM

theorem ceiling_from_setup {initial state : MachineState}
    (hn : 2 ≤ initial.indices 0) (hp : state.pc=address 11) (h : Cache initial state)
    (hm : state.indices 107700=phaseM (initial.indices 0) (initial.indices 107800))
    (hk : state.indices 107710=1) :
    ∃ ticks final,execute phaseProgram ticks state=some final ∧ final.pc=address 17 ∧
      ticks ≤ 442*initial.indices 0+87 ∧ KReady initial (phaseK (initial.indices 0)) final := by
  obtain ⟨ready,hP,hpcP,hReady⟩:=ceiling_target_prefix hp h hm hk
  obtain ⟨final,hLoop,hpcF,hFinal⟩:=NLARootPhaseParametersCeiling.ceiling_loop initial hn
    (phaseK (initial.indices 0)-1) 1 ready (by have hpos:=phaseK_positive (initial.indices 0);omega) hpcP hReady
  refine ⟨87+(442*(phaseK (initial.indices 0)-1)+438),final,?_,hpcF,?_,hFinal⟩
  · rw [execute_add,hP,Option.bind_some];exact hLoop
  · have hpos:=phaseK_positive (initial.indices 0)
    have hupper:=phaseK_upper (initial.indices 0) (by omega)
    omega

theorem phaseProgram_execution (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0) :
    ∃ ticks final,execute phaseProgram ticks initial=some final ∧ final.pc=address 17 ∧
      ticks ≤ 10000*(initial.indices 0+1) ∧ Cache initial final ∧
      final.indices 107700=phaseM (initial.indices 0) (initial.indices 107800) ∧
      final.indices 107710=phaseK (initial.indices 0) := by
  obtain ⟨mTicks,mState,hM,hpcM,hBoundM,hCacheM,hm,hk⟩:=m_prefix initial hp hn
  obtain ⟨kTicks,final,hK,hpcF,hBoundK,hReady⟩:=ceiling_from_setup hn hpcM hCacheM hm hk
  refine ⟨mTicks+kTicks,final,?_,hpcF,by omega,hReady.cache,hReady.m,hReady.k⟩
  rw [execute_add,hM,Option.bind_some];exact hK

end NLARootPhaseParametersRuntime
end
