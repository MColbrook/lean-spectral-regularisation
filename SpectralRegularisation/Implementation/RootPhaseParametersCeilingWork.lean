module

public import SpectralRegularisation.Implementation.RootPhaseParametersStagesWork

@[expose] public section

/-! Actual bounded ceiling scan, with every power and guard charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersCeiling
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram NLARootPhaseParametersCache
  NLARootPhaseParametersStages NLARootPhaseParameters

theorem ceiling_pc {initial state : MachineState} {j : ℕ}
    (h : KReady initial j state) (pc : ℕ) : KReady initial j {state with pc:=pc} := by
  exact {h with cache:=h.cache.pc pc}

theorem ceiling_power {initial state after : MachineState} {j : ℕ}
    (h : KReady initial j state)
    (hp : NLARootPhaseNatPower.Result {state with pc:=0} after) : KReady initial j after := by
  exact {
    cache:=h.cache.power hp
    m:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.m
    target:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.target
    k:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.k
    base:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.base
    exponent:=(hp.indices _ (by decide) (by decide) (by decide)).trans h.exponent}

theorem power_value {initial state after : MachineState} {j : ℕ}
    (h : KReady initial j state)
    (hp : NLARootPhaseNatPower.Result {state with pc:=0} after) :
    after.indices 107852=j^144 := by
  have hValue : after.indices 107852=(state.indices 107850)^(state.indices 107851) := hp.value
  rw [h.base,h.exponent] at hValue
  exact hValue

theorem save_ready {initial state : MachineState} (h : Cache initial state)
    (hm : state.indices 107700=phaseM (initial.indices 0) (initial.indices 107800))
    (hk : state.indices 107710=1) (hout : state.indices 107852=(initial.indices 0)^25) :
    KReady initial 1 (prepared 13 14 saveKAssignments state) := by
  refine ⟨cache_prepared h 13 14 saveKAssignments (by simp [setupLists]),?_,?_,?_,?_,?_⟩ <;>
    simp [prepared,callResult,saveKAssignments,run,applyAssignment,value,destination,
      hm,hk,hout,h.zero]

theorem advance_ready {initial state : MachineState} {j : ℕ} (h : KReady initial j state) :
    KReady initial (j+1) (prepared 16 14 advanceKAssignments state) := by
  refine ⟨cache_prepared h.cache 16 14 advanceKAssignments (by simp [setupLists]),?_,?_,?_,?_,?_⟩ <;>
    simp [prepared,callResult,advanceKAssignments,run,applyAssignment,value,destination,
      h.m,h.target,h.k,h.cache.zero,h.cache.one]

theorem stop_execute {initial state : MachineState} {j : ℕ} (h : KReady initial j state)
    (hpc : state.pc=address 14) (hstop : (initial.indices 0)^25 ≤ j^144) :
    ∃ after,execute phaseProgram 438 state=some after ∧
      after.pc=address 17 ∧ KReady initial j after := by
  obtain ⟨powered,he,hpp,hpr⟩:=power_call 14 15 (by decide) rfl state hpc
  have hReady:=ceiling_power h hpr
  have hout:=power_value h hpr
  have hGuard:=guard_execute 15 107852 107805 16 17 (by decide) rfl powered hpp
  have hg : ¬powered.indices 107852 < powered.indices 107805 := by
    rw [hReady.target,hout];omega
  refine ⟨{powered with pc:=address 17},?_,rfl,ceiling_pc hReady _⟩
  have hE : 3*state.indices 107851+5=437 := by rw [h.exponent]
  rw [hE] at he
  rw [show 438=437+1 by rfl,execute_add,he,Option.bind_some]
  simpa only [guardResult,if_neg hg] using hGuard

theorem advance_execute {initial state : MachineState} {j : ℕ} (h : KReady initial j state)
    (hpc : state.pc=address 14) (hgo : j^144 < (initial.indices 0)^25) :
    ∃ after,execute phaseProgram 442 state=some after ∧
      after.pc=address 14 ∧ KReady initial (j+1) after := by
  obtain ⟨powered,he,hpp,hpr⟩:=power_call 14 15 (by decide) rfl state hpc
  have hReady:=ceiling_power h hpr
  have hout:=power_value h hpr
  have hGuard:=guard_execute 15 107852 107805 16 17 (by decide) rfl powered hpp
  have hg : powered.indices 107852 < powered.indices 107805 := by
    rw [hReady.target,hout];exact hgo
  let guarded : MachineState := {powered with pc:=address 16}
  have hG : execute phaseProgram 1 powered=some guarded := by
    simpa only [guardResult,if_pos hg] using hGuard
  have hA:=setup_execute 16 14 advanceKAssignments (by decide) rfl guarded rfl
  refine ⟨prepared 16 14 advanceKAssignments guarded,?_,rfl,advance_ready (ceiling_pc hReady _)⟩
  have hE : 3*state.indices 107851+5=437 := by rw [h.exponent]
  rw [hE] at he
  rw [show 442=437+(1+4) by rfl,execute_add,he,Option.bind_some,
    execute_add,hG,Option.bind_some]
  simpa only [show advanceKAssignments.length+1=4 by rfl] using hA

theorem ceiling_loop (initial : MachineState) (hn : 2 ≤ initial.indices 0) (remaining : ℕ) :
    ∀ (j : ℕ) (state : MachineState),j+remaining=phaseK (initial.indices 0) →
      state.pc=address 14 → KReady initial j state →
      ∃ final,execute phaseProgram (442*remaining+438) state=some final ∧
        final.pc=address 17 ∧ KReady initial (phaseK (initial.indices 0)) final := by
  induction remaining with
  | zero =>
    intro j state hj hpc h
    have hjm : j=phaseK (initial.indices 0) := by omega
    subst j
    simpa using stop_execute h hpc (phaseK_feasible _)
  | succ remaining ih =>
    intro j state hj hpc h
    have hgo:=phaseK_minimal (initial.indices 0) (by omega) j (by omega)
    obtain ⟨after,hA,hpcA,hReady⟩:=advance_execute h hpc hgo
    obtain ⟨final,hF,hpcF,hFinal⟩:=ih (j+1) after (by omega) hpcA hReady
    refine ⟨final,?_,hpcF,hFinal⟩
    rw [show 442*(remaining+1)+438=442+(442*remaining+438) by omega,
      execute_add,hA,Option.bind_some]
    exact hF

end NLARootPhaseParametersCeiling
end
