module

public import SpectralRegularisation.Implementation.RootPhaseParametersCacheWork

@[expose] public section

/-! Internally constructed stage/loop data and actual setup/power calls
for the approved m/k producer. No stage certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersStages
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootPhaseParametersProgram NLARootPhaseParametersCache NLARootPhaseParameters

def setupLists : List (List Assignment) := [phaseZeroAssignments,phaseOneAssignments,
  targetMAssignments,saveMAssignments,advanceMAssignments,targetKAssignments,
  saveKAssignments,advanceKAssignments]

structure FloorReady (initial : MachineState) (u v j : ℕ) (state : MachineState) : Prop where
  cache : Cache initial state
  u_value : state.indices 107802=u
  v_value : state.indices 107803=v
  target : state.indices 107804=(initial.indices 0)^u
  m : state.indices 107700=j
  k : state.indices 107710=1
  base : state.indices 107850=j+1
  exponent : state.indices 107851=v

structure KReady (initial : MachineState) (j : ℕ) (state : MachineState) : Prop where
  cache : Cache initial state
  m : state.indices 107700=phaseM (initial.indices 0) (initial.indices 107800)
  target : state.indices 107805=(initial.indices 0)^25
  k : state.indices 107710=j
  base : state.indices 107850=j
  exponent : state.indices 107851=144

theorem setup_destinations (args : List Assignment) (ha : args∈setupLists) :
    ∀ a∈args,destination a=107700 ∨ destination a=107710 ∨
      (107801 ≤ destination a ∧ destination a<108000) := by
  simp [setupLists] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [phaseZeroAssignments,phaseOneAssignments,targetMAssignments,saveMAssignments,
      advanceMAssignments,targetKAssignments,saveKAssignments,advanceKAssignments,destination]

theorem setup_keeps (args : List Assignment) (ha : args∈setupLists) :
    ∀ a∈args,∀ i∈[107801,107807,107808,107809],i≠destination a := by
  simp [setupLists] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [phaseZeroAssignments,phaseOneAssignments,targetMAssignments,saveMAssignments,
      advanceMAssignments,targetKAssignments,saveKAssignments,advanceKAssignments,destination]

theorem cache_prepared {initial state : MachineState} (h : Cache initial state)
    (b next : ℕ) (args : List Assignment) (ha : args∈setupLists) :
    Cache initial (prepared b next args state) := by
  exact ((h.pc 0).after_setup args (setup_destinations args ha) (setup_keeps args ha)).pc (address next)

theorem initial_prepared (initial : MachineState) : Cache initial (prepared 0 1 initialAssignments initial) := by
  exact ((initial_cache {initial with pc:=0}).initial_pc).pc (address 1)

theorem initial_values (initial : MachineState) :
    (prepared 0 1 initialAssignments initial).indices 107700=1 ∧
      (prepared 0 1 initialAssignments initial).indices 107710=1 :=
  initial_outputs {initial with pc:=0}

theorem prepared_index (b next : ℕ) (args : List Assignment) (state : MachineState) (i : ℕ)
    (hi : ∀ a∈args,i≠destination a) : (prepared b next args state).indices i=state.indices i :=
  run_index_outside args {state with pc:=0} i hi

theorem phase_zero_values (state : MachineState) :
    (prepared 3 5 phaseZeroAssignments state).indices 107802=947 ∧
      (prepared 3 5 phaseZeroAssignments state).indices 107803=1000 := by
  simp [prepared,callResult,phaseZeroAssignments,run,applyAssignment,value,destination]

theorem phase_one_values (state : MachineState) :
    (prepared 4 5 phaseOneAssignments state).indices 107802=39 ∧
      (prepared 4 5 phaseOneAssignments state).indices 107803=50 := by
  simp [prepared,callResult,phaseOneAssignments,run,applyAssignment,value,destination]

theorem targetM_values {initial state : MachineState} (h : Cache initial state) (u : ℕ)
    (hu : state.indices 107802=u) :
    (prepared 5 6 targetMAssignments state).indices 107850=initial.indices 0 ∧
      (prepared 5 6 targetMAssignments state).indices 107851=u := by
  simp [prepared,callResult,targetMAssignments,run,applyAssignment,value,destination,h.n,h.zero,hu]

theorem targetK_values {initial state : MachineState} (h : Cache initial state) :
    (prepared 11 12 targetKAssignments state).indices 107850=initial.indices 0 ∧
      (prepared 11 12 targetKAssignments state).indices 107851=25 := by
  simp [prepared,callResult,targetKAssignments,run,applyAssignment,value,destination,h.n,h.zero]

theorem power_call (b next : ℕ) (hb : b<18)
    (hBlock : block b=call b next NLARootPhaseNatPower.powerProgram)
    (state : MachineState) (hp : state.pc=address b) :
    ∃ after,execute phaseProgram (3*state.indices 107851+5) state=some after ∧
      after.pc=address next ∧ NLARootPhaseNatPower.Result {state with pc:=0} after := by
  obtain ⟨after,he,hh,_,hr⟩:=NLARootPhaseNatPower.powerProgram_correct {state with pc:=0} rfl
  refine ⟨callResult b next after,?_,rfl,?_⟩
  · simpa only [show 3*state.indices 107851+4+1=3*state.indices 107851+5 by omega] using
      execute_call b next NLARootPhaseNatPower.powerProgram hb hBlock state after hp
        (3*state.indices 107851+4) he hh
  · exact {hr with}

theorem result_of_values (initial final : MachineState) (hn : 2 ≤ initial.indices 0)
    (h : Cache initial final)
    (hm : final.indices 107700=phaseM (initial.indices 0) (initial.indices 107800))
    (hk : final.indices 107710=phaseK (initial.indices 0)) : Result initial final := by
  have hM:=phaseM_bounds (initial.indices 0) (initial.indices 107800) hn
  have hN : 1 ≤ initial.indices 0 := by omega
  refine {
    memory:=h.memory
    reals:=h.reals
    indices:=fun i hi700 hi710 hi=>h.indices i ⟨hi700,hi710,hi⟩
    dimension:=h.dimension
    depth:=h.depth
    m_value:=hm
    k_value:=hk
    m_positive:=by rw [hm];exact hM.1
    m_upper:=by rw [hm];exact hM.2
    k_positive:=by rw [hk];exact phaseK_positive _
    k_upper:=by rw [hk];exact phaseK_upper _ hN
    depth_zero_window:=?_
    depth_zero_largest:=?_
    depth_one_window:=?_
    depth_one_largest:=?_
    terminal_m:=?_
    k_feasible:=?_
    k_minimal:=?_
    k_least:=?_}
  · intro hz;rw [hm,hz]
    exact ⟨(phaseM_zero_spec _ hn).2.2.1,(phaseM_zero_spec _ hn).2.2.2.1⟩
  · intro hz j hj;rw [hm,hz]
    exact (phaseM_zero_spec _ hn).2.2.2.2 j hj
  · intro hz;rw [hm,hz]
    exact ⟨(phaseM_one_spec _ hn).2.2.1,(phaseM_one_spec _ hn).2.2.2.1⟩
  · intro hz j hj;rw [hm,hz]
    exact (phaseM_one_spec _ hn).2.2.2.2 j hj
  · intro hd;rw [hm];exact phaseM_terminal _ _ hd
  · rw [hk];exact phaseK_feasible _
  · intro j hj;rw [hk] at hj;exact phaseK_minimal _ hN j hj
  · intro j hj;rw [hk];exact phaseK_least _ hN j hj

end NLARootPhaseParametersStages
end
