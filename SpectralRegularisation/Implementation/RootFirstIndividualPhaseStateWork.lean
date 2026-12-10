module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseDataWork

@[expose] public section

/-! Actual natural-register setup and restoration,including the restored
live frontier. All phase scratch beyond it is dead,not asserted untouched. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLANaturalIndexCode

def prepared (s : MachineState) : MachineState := run initialAssignments {s with pc:=0}
def finished (s : MachineState) : MachineState := run finishAssignments {s with pc:=0}

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory :=
  run_memory initialAssignments {s with pc:=0}

theorem prepared_reals (s : MachineState) : (prepared s).registers=s.registers :=
  run_reals initialAssignments {s with pc:=0}

theorem prepared_frame (s : MachineState) (i : ℕ)
    (h1 : i < 34000 ∨ 34004 ≤ i) (h2 : i < 40400 ∨ 40501 ≤ i)
    (h3 : i < 127000 ∨ 127200 ≤ i) : (prepared s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hi : i∉initialAssignments.map destination := by
    simp [initialAssignments,cacheMap,List.range_succ,destination]
    omega
  exact fun he=>hi (List.mem_map.mpr ⟨a,ha,he.symm⟩)

theorem prepared_values (s : MachineState) :
    (prepared s).indices 127090=0 ∧ (prepared s).indices 127000=s.indices 0 ∧
    (prepared s).indices 127001=s.indices 1 ∧ (prepared s).indices 127002=s.indices 2 ∧
    (prepared s).indices 127045=s.indices 4500 ∧ (prepared s).indices 127031=s.indices 31 ∧
    (prepared s).indices 34000=s.indices 0 ∧ (prepared s).indices 34001=s.indices 126150 ∧
    (prepared s).indices 34002=s.indices 126152 ∧ (prepared s).indices 34003=s.indices 31 ∧
    (prepared s).indices 40400=s.indices 0+1 ∧ (prepared s).indices 40401=s.indices 0+1 ∧
    (prepared s).indices 40402=s.indices 0 ∧ (prepared s).indices 40404=s.indices 126150 ∧
    (prepared s).indices 40405=s.indices 126152 ∧ (prepared s).indices 40406=s.indices 120004 ∧
    (prepared s).indices 40500=s.indices 0 := by
  simp [prepared,initialAssignments,cacheMap,List.range_succ,run,applyAssignment,
    destination,value,Function.update]

theorem prepared_metadata (s : MachineState) (k : ℕ) (hk : k < 21) :
    (prepared s).indices (127115+k)=s.indices (15+k) := by
  interval_cases k <;>
    simp [prepared,initialAssignments,cacheMap,List.range_succ,run,applyAssignment,
      destination,value,Function.update]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory :=
  run_memory finishAssignments {s with pc:=0}

theorem finished_reals (s : MachineState) : (finished s).registers=s.registers :=
  run_reals finishAssignments {s with pc:=0}

theorem finished_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i < 127150 ∨ 127152 ≤ i) : (finished s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hn : i∉finishAssignments.map destination := by
    simp [finishAssignments,List.range_succ,destination]
    omega
  exact fun he=>hn (List.mem_map.mpr ⟨a,ha,he.symm⟩)

theorem finished_values (s : MachineState) (hz : s.indices 127090=0) :
    (finished s).indices 127150=s.indices 1 ∧ (finished s).indices 127151=s.indices 40519 ∧
    (finished s).indices 0=s.indices 127000 ∧ (finished s).indices 1=s.indices 127001 ∧
    (finished s).indices 2=s.indices 127002 ∧ (finished s).indices 4500=s.indices 127045 := by
  simp [finished,finishAssignments,List.range_succ,run,applyAssignment,destination,value,Function.update,hz]

theorem finished_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35)
    (hz : s.indices 127090=0) :
    (finished s).indices i=s.indices (127115+(i-15)) := by
  interval_cases i <;>
    simp [finished,finishAssignments,List.range_succ,run,applyAssignment,
      destination,value,Function.update,hz]

end NLARootFirstIndividualPhase
end
