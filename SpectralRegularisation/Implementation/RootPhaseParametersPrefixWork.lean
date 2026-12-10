module

public import SpectralRegularisation.Implementation.RootPhaseParametersStagesWork

@[expose] public section

/-! Executed setup and dispatch for all three recursion-depth cases,
followed by actual power preparation of both scan targets. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram NLARootPhaseParametersCache
  NLARootPhaseParametersStages NLARootPhaseParameters

theorem initial_execute (initial : MachineState) (hp : initial.pc=0) :
    execute phaseProgram 7 initial=some (prepared 0 1 initialAssignments initial) := by
  exact setup_execute 0 1 initialAssignments (by decide) rfl initial hp

theorem phase_zero_prefix (initial : MachineState) (hp : initial.pc=0)
    (hd : initial.indices 107800=0) :
    ∃ state,execute phaseProgram 11 initial=some state ∧ state.pc=address 5 ∧
      Cache initial state ∧ state.indices 107802=947 ∧ state.indices 107803=1000 ∧
      state.indices 107700=1 ∧ state.indices 107710=1 := by
  let setup:=prepared 0 1 initialAssignments initial
  have hI:=initial_execute initial hp
  have hC:=initial_prepared initial
  have hMK:=initial_values initial
  have hg : setup.indices 107800 < setup.indices 107807 := by rw [hC.depth,hC.one,hd];decide
  let guarded : MachineState := {setup with pc:=address 3}
  have hG : execute phaseProgram 1 setup=some guarded := by
    simpa only [guardResult,if_pos hg] using guard_execute 1 107800 107807 3 2 (by decide) rfl setup rfl
  have hA:=setup_execute 3 5 phaseZeroAssignments (by decide) rfl guarded rfl
  let state:=prepared 3 5 phaseZeroAssignments guarded
  refine ⟨state,?_,rfl,cache_prepared (hC.pc _) 3 5 phaseZeroAssignments (by simp [setupLists]),
    (phase_zero_values guarded).1,(phase_zero_values guarded).2,?_,?_⟩
  · rw [show 11=7+(1+3) by rfl,execute_add,hI,Option.bind_some,execute_add,hG,Option.bind_some]
    exact hA
  · exact (prepared_index 3 5 phaseZeroAssignments guarded 107700
      (by simp [phaseZeroAssignments,destination])).trans hMK.1
  · exact (prepared_index 3 5 phaseZeroAssignments guarded 107710
      (by simp [phaseZeroAssignments,destination])).trans hMK.2

theorem phase_one_prefix (initial : MachineState) (hp : initial.pc=0)
    (hd : initial.indices 107800=1) :
    ∃ state,execute phaseProgram 12 initial=some state ∧ state.pc=address 5 ∧
      Cache initial state ∧ state.indices 107802=39 ∧ state.indices 107803=50 ∧
      state.indices 107700=1 ∧ state.indices 107710=1 := by
  let setup:=prepared 0 1 initialAssignments initial
  have hI:=initial_execute initial hp
  have hC:=initial_prepared initial
  have hMK:=initial_values initial
  have hg : ¬setup.indices 107800 < setup.indices 107807 := by rw [hC.depth,hC.one,hd];decide
  let guarded : MachineState := {setup with pc:=address 2}
  have hG : execute phaseProgram 1 setup=some guarded := by
    simpa only [guardResult,if_neg hg] using guard_execute 1 107800 107807 3 2 (by decide) rfl setup rfl
  have hg2 : guarded.indices 107800 < guarded.indices 107809 := by
    change setup.indices 107800 < setup.indices 107809
    rw [hC.depth,hC.two,hd];decide
  let guarded2 : MachineState := {guarded with pc:=address 4}
  have hG2 : execute phaseProgram 1 guarded=some guarded2 := by
    simpa only [guardResult,if_pos hg2] using guard_execute 2 107800 107809 4 11 (by decide) rfl guarded rfl
  have hA:=setup_execute 4 5 phaseOneAssignments (by decide) rfl guarded2 rfl
  let state:=prepared 4 5 phaseOneAssignments guarded2
  refine ⟨state,?_,rfl,cache_prepared (hC.pc _) 4 5 phaseOneAssignments (by simp [setupLists]),
    (phase_one_values guarded2).1,(phase_one_values guarded2).2,?_,?_⟩
  · rw [show 12=7+(1+(1+3)) by rfl,execute_add,hI,Option.bind_some,
      execute_add,hG,Option.bind_some,execute_add,hG2,Option.bind_some]
    exact hA
  · exact (prepared_index 4 5 phaseOneAssignments guarded2 107700
      (by simp [phaseOneAssignments,destination])).trans hMK.1
  · exact (prepared_index 4 5 phaseOneAssignments guarded2 107710
      (by simp [phaseOneAssignments,destination])).trans hMK.2

theorem terminal_prefix (initial : MachineState) (hp : initial.pc=0)
    (hd : 2 ≤ initial.indices 107800) :
    ∃ state,execute phaseProgram 9 initial=some state ∧ state.pc=address 11 ∧
      Cache initial state ∧ state.indices 107700=1 ∧ state.indices 107710=1 := by
  let setup:=prepared 0 1 initialAssignments initial
  have hI:=initial_execute initial hp
  have hC:=initial_prepared initial
  have hMK:=initial_values initial
  have hg : ¬setup.indices 107800 < setup.indices 107807 := by rw [hC.depth,hC.one];omega
  let guarded : MachineState := {setup with pc:=address 2}
  have hG : execute phaseProgram 1 setup=some guarded := by
    simpa only [guardResult,if_neg hg] using guard_execute 1 107800 107807 3 2 (by decide) rfl setup rfl
  have hg2 : ¬guarded.indices 107800 < guarded.indices 107809 := by
    change ¬setup.indices 107800 < setup.indices 107809
    rw [hC.depth,hC.two];omega
  have hG2 : execute phaseProgram 1 guarded=some {guarded with pc:=address 11} := by
    simpa only [guardResult,if_neg hg2] using guard_execute 2 107800 107809 4 11 (by decide) rfl guarded rfl
  refine ⟨{guarded with pc:=address 11},?_,rfl,hC.pc _,hMK.1,hMK.2⟩
  rw [show 9=7+(1+1) by rfl,execute_add,hI,Option.bind_some,execute_add,hG,Option.bind_some]
  exact hG2

theorem floor_target_prefix {initial state : MachineState} (u v : ℕ)
    (hp : state.pc=address 5) (h : Cache initial state)
    (hu : state.indices 107802=u) (hv : state.indices 107803=v)
    (hm : state.indices 107700=1) (hk : state.indices 107710=1) :
    ∃ after,execute phaseProgram (3*u+13) state=some after ∧
      after.pc=address 8 ∧ FloorReady initial u v 1 after := by
  let setup:=prepared 5 6 targetMAssignments state
  have hA:=setup_execute 5 6 targetMAssignments (by decide) rfl state hp
  change execute phaseProgram 3 state=some setup at hA
  have hC:=cache_prepared h 5 6 targetMAssignments (by simp [setupLists])
  have hVal:=targetM_values h u hu
  have hBase : setup.indices 107850=initial.indices 0 := hVal.1
  have hExponent : setup.indices 107851=u := hVal.2
  obtain ⟨powered,hP,hpcP,hResult⟩:=power_call 6 7 (by decide) rfl setup rfl
  have hE : 3*setup.indices 107851+5=3*u+5 := by rw [hVal.2]
  rw [hE] at hP
  have hOut : powered.indices 107852=(initial.indices 0)^u := by
    have hPower : powered.indices 107852=(setup.indices 107850)^(setup.indices 107851) := hResult.value
    rw [hBase,hExponent] at hPower
    exact hPower
  have hU : powered.indices 107802=u := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 5 6 targetMAssignments state 107802 (by simp [targetMAssignments,destination])).trans hu)
  have hV : powered.indices 107803=v := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 5 6 targetMAssignments state 107803 (by simp [targetMAssignments,destination])).trans hv)
  have hM : powered.indices 107700=1 := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 5 6 targetMAssignments state 107700 (by simp [targetMAssignments,destination])).trans hm)
  have hK : powered.indices 107710=1 := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 5 6 targetMAssignments state 107710 (by simp [targetMAssignments,destination])).trans hk)
  have hS:=setup_execute 7 8 saveMAssignments (by decide) rfl powered hpcP
  change execute phaseProgram 5 powered=some (prepared 7 8 saveMAssignments powered) at hS
  let after:=prepared 7 8 saveMAssignments powered
  refine ⟨after,?_,rfl,?_⟩
  · rw [show 3*u+13=3+((3*u+5)+5) by omega,execute_add,hA,Option.bind_some,
      execute_add,hP,Option.bind_some]
    exact hS
  · refine ⟨cache_prepared (hC.power hResult) 7 8 saveMAssignments (by simp [setupLists]),?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [after,prepared,callResult,saveMAssignments,run,applyAssignment,value,destination,
        hU,hV,hM,hK,hOut,(hC.power hResult).zero,(hC.power hResult).one]

theorem ceiling_target_prefix {initial state : MachineState}
    (hp : state.pc=address 11) (h : Cache initial state)
    (hm : state.indices 107700=phaseM (initial.indices 0) (initial.indices 107800))
    (hk : state.indices 107710=1) :
    ∃ after,execute phaseProgram 87 state=some after ∧ after.pc=address 14 ∧ KReady initial 1 after := by
  let setup:=prepared 11 12 targetKAssignments state
  have hA:=setup_execute 11 12 targetKAssignments (by decide) rfl state hp
  change execute phaseProgram 3 state=some setup at hA
  have hC:=cache_prepared h 11 12 targetKAssignments (by simp [setupLists])
  have hVal:=targetK_values h
  have hBase : setup.indices 107850=initial.indices 0 := hVal.1
  have hExponent : setup.indices 107851=25 := hVal.2
  obtain ⟨powered,hP,hpcP,hResult⟩:=power_call 12 13 (by decide) rfl setup rfl
  have hE : 3*setup.indices 107851+5=80 := by rw [hVal.2]
  rw [hE] at hP
  have hOut : powered.indices 107852=(initial.indices 0)^25 := by
    have hPower : powered.indices 107852=(setup.indices 107850)^(setup.indices 107851) := hResult.value
    rw [hBase,hExponent] at hPower
    exact hPower
  have hM : powered.indices 107700=phaseM (initial.indices 0) (initial.indices 107800) := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 11 12 targetKAssignments state 107700 (by simp [targetKAssignments,destination])).trans hm)
  have hK : powered.indices 107710=1 := by
    exact (hResult.indices _ (by decide) (by decide) (by decide)).trans
      ((prepared_index 11 12 targetKAssignments state 107710 (by simp [targetKAssignments,destination])).trans hk)
  have hS:=setup_execute 13 14 saveKAssignments (by decide) rfl powered hpcP
  change execute phaseProgram 4 powered=some (prepared 13 14 saveKAssignments powered) at hS
  let after:=prepared 13 14 saveKAssignments powered
  refine ⟨after,?_,rfl,?_⟩
  · rw [show 87=3+(80+4) by rfl,execute_add,hA,Option.bind_some,execute_add,hP,Option.bind_some]
    exact hS
  · refine ⟨cache_prepared (hC.power hResult) 13 14 saveKAssignments (by simp [setupLists]),?_,?_,?_,?_,?_⟩ <;>
      simp [after,prepared,callResult,saveKAssignments,run,applyAssignment,value,destination,
        hM,hK,hOut,(hC.power hResult).zero]

end NLARootPhaseParametersPrefix
end
