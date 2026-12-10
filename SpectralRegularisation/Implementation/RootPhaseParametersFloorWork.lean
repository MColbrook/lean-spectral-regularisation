module

public import SpectralRegularisation.Implementation.RootPhaseParametersStagesWork

@[expose] public section

/-! Actual bounded floor scan. The target, current candidate, and every
power are constructed by executed instructions; the mathematical window
only proves which ordinary comparison is taken. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersFloor
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram NLARootPhaseParametersCache
  NLARootPhaseParametersStages NLARootPhaseParameters

theorem floor_pc {initial state : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state) (pc : ℕ) :
    FloorReady initial u v j {state with pc:=pc} := by
  exact {h with cache:=h.cache.pc pc}

theorem floor_power {initial state after : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state)
    (hp : NLARootPhaseNatPower.Result {state with pc:=0} after) :
    FloorReady initial u v j after := by
  exact {
    cache:=h.cache.power hp
    u_value:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.u_value
    v_value:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.v_value
    target:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.target
    m:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.m
    k:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.k
    base:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.base
    exponent:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.exponent}

theorem power_value {initial state after : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state)
    (hp : NLARootPhaseNatPower.Result {state with pc:=0} after) :
    after.indices 107852=(j+1)^v := by
  have hValue : after.indices 107852=(state.indices 107850)^(state.indices 107851) := hp.value
  rw [h.base,h.exponent] at hValue
  exact hValue

theorem save_ready {initial state : MachineState} {u v : ℕ}
    (h : Cache initial state) (hu : state.indices 107802=u)
    (hv : state.indices 107803=v) (hm : state.indices 107700=1)
    (hk : state.indices 107710=1)
    (hout : state.indices 107852=(initial.indices 0)^u) :
    FloorReady initial u v 1 (prepared 7 8 saveMAssignments state) := by
  refine ⟨cache_prepared h 7 8 saveMAssignments (by simp [setupLists]),?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [prepared,callResult,saveMAssignments,run,applyAssignment,value,destination,
      hu,hv,hm,hk,hout,h.zero,h.one]

theorem advance_ready {initial state : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state) :
    FloorReady initial u v (j+1) (prepared 10 8 advanceMAssignments state) := by
  refine ⟨cache_prepared h.cache 10 8 advanceMAssignments (by simp [setupLists]),?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [prepared,callResult,advanceMAssignments,run,applyAssignment,value,destination,
      h.u_value,h.v_value,h.target,h.m,h.k,h.cache.zero,h.cache.one]

theorem stop_execute {initial state : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state) (hpc : state.pc=address 8)
    (hstop : (initial.indices 0)^u < (j+1)^v) :
    ∃ after,execute phaseProgram (3*v+6) state=some after ∧
      after.pc=address 11 ∧ FloorReady initial u v j after := by
  obtain ⟨powered,he,hpp,hpr⟩:=power_call 8 9 (by decide) rfl state hpc
  have hReady:=floor_power h hpr
  have hout:=power_value h hpr
  have hGuard:=guard_execute 9 107804 107852 11 10 (by decide) rfl powered hpp
  have hg : powered.indices 107804 < powered.indices 107852 := by
    rw [hReady.target,hout];exact hstop
  refine ⟨{powered with pc:=address 11},?_,rfl,floor_pc hReady _⟩
  rw [show 3*v+6=(3*v+5)+1 by omega,execute_add]
  rw [show 3*v+5=3*state.indices 107851+5 by rw [h.exponent],he,Option.bind_some]
  simpa only [guardResult,if_pos hg] using hGuard

theorem advance_execute {initial state : MachineState} {u v j : ℕ}
    (h : FloorReady initial u v j state) (hpc : state.pc=address 8)
    (hgo : (j+1)^v ≤ (initial.indices 0)^u) :
    ∃ after,execute phaseProgram (3*v+11) state=some after ∧
      after.pc=address 8 ∧ FloorReady initial u v (j+1) after := by
  obtain ⟨powered,he,hpp,hpr⟩:=power_call 8 9 (by decide) rfl state hpc
  have hReady:=floor_power h hpr
  have hout:=power_value h hpr
  have hGuard:=guard_execute 9 107804 107852 11 10 (by decide) rfl powered hpp
  have hg : ¬powered.indices 107804 < powered.indices 107852 := by
    rw [hReady.target,hout];omega
  let guarded : MachineState := {powered with pc:=address 10}
  have hG : execute phaseProgram 1 powered=some guarded := by
    simpa only [guardResult,if_neg hg] using hGuard
  have hA:=setup_execute 10 8 advanceMAssignments (by decide) rfl guarded rfl
  refine ⟨prepared 10 8 advanceMAssignments guarded,?_,rfl,advance_ready (floor_pc hReady _)⟩
  rw [show 3*v+11=(3*v+5)+(1+5) by omega,execute_add]
  rw [show 3*v+5=3*state.indices 107851+5 by rw [h.exponent],he,Option.bind_some]
  rw [execute_add,hG,Option.bind_some]
  simpa only [show advanceMAssignments.length+1=5 by rfl] using hA

theorem floor_loop (initial : MachineState) (u v m : ℕ)
    (hfeasible : m^v ≤ (initial.indices 0)^u)
    (hnext : (initial.indices 0)^u < (m+1)^v) (remaining : ℕ) :
    ∀ (j : ℕ) (state : MachineState),j+remaining=m →
      state.pc=address 8 → FloorReady initial u v j state →
      ∃ final,execute phaseProgram ((3*v+11)*remaining+3*v+6) state=some final ∧
        final.pc=address 11 ∧ FloorReady initial u v m final := by
  induction remaining with
  | zero =>
    intro j state hj hpc h
    have hjm : j=m := by omega
    subst j
    simpa using stop_execute h hpc hnext
  | succ remaining ih =>
    intro j state hj hpc h
    have hgo : (j+1)^v ≤ (initial.indices 0)^u :=
      (pow_le_pow_left₀ (Nat.zero_le (j+1)) (by omega : j+1 ≤ m) v).trans hfeasible
    obtain ⟨after,hA,hpcA,hReady⟩:=advance_execute h hpc hgo
    obtain ⟨final,hF,hpcF,hFinal⟩:=ih (j+1) after (by omega) hpcA hReady
    refine ⟨final,?_,hpcF,hFinal⟩
    rw [show (3*v+11)*(remaining+1)+3*v+6=
      (3*v+11)+((3*v+11)*remaining+3*v+6) by rw [Nat.mul_succ];omega,
      execute_add,hA,Option.bind_some]
    exact hF

end NLARootPhaseParametersFloor
end
