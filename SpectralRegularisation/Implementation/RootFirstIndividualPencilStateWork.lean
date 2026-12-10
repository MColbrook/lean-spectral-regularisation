module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilDataWork

@[expose] public section

/-! Exact natural-register effects of the three literal SSA blocks.
All original caller words are saved before either actual kernel runs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLANaturalIndexCode

def prepared (s : MachineState) : MachineState := run initialAssignments {s with pc:=0}
def paired (s : MachineState) : MachineState := run pairAssignments {s with pc:=0}
def finished (s : MachineState) : MachineState := run finishAssignments {s with pc:=0}

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory :=
  run_memory initialAssignments {s with pc:=0}

theorem prepared_reals (s : MachineState) : (prepared s).registers=s.registers :=
  run_reals initialAssignments {s with pc:=0}

theorem prepared_frame (s : MachineState) (i : ℕ)
    (h1 : i < 116060 ∨ 116093 ≤ i) (h2 : i < 126000 ∨ 126200 ≤ i) :
    (prepared s).indices i=s.indices i := by
  change (run initialAssignments {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  have hi : i∉initialAssignments.map destination := by
    simp only [initialAssignments,cacheMap,List.range_succ,List.range_zero,List.map_append,
      List.map_cons,List.map_nil,List.append_assoc,List.nil_append,
      List.mem_cons,List.mem_append,List.not_mem_nil,or_false,destination]
    omega
  exact fun he=>hi (List.mem_map.mpr ⟨a,ha,he.symm⟩)

theorem prepared_values (s : MachineState) :
    (prepared s).indices 126090=0 ∧
    (prepared s).indices 126000=s.indices 0 ∧
    (prepared s).indices 126001=s.indices 1 ∧ (prepared s).indices 126002=s.indices 2 ∧
    (prepared s).indices 126045=s.indices 4500 ∧ (prepared s).indices 126031=s.indices 31 ∧
    (prepared s).indices 126020=s.indices 31 ∧ (prepared s).indices 126021=2*s.indices 0 ∧
    (prepared s).indices 126022=arena (s.indices 0) (s.indices 31) ∧
    (prepared s).indices 116060=s.indices 0 ∧ (prepared s).indices 116061=s.indices 110013 ∧
    (prepared s).indices 116062=s.indices 31 ∧ (prepared s).indices 116070=0 ∧
    (prepared s).indices 116090=0 ∧ (prepared s).indices 116091=1 ∧ (prepared s).indices 116092=2 := by
  simp [prepared,initialAssignments,cacheMap,List.range_succ,run,applyAssignment,
    destination,value,Function.update,arena,Nat.mul_comm]

theorem prepared_metadata (s : MachineState) (k : ℕ) (hk : k < 21) :
    (prepared s).indices (126115+k)=s.indices (15+k) := by
  interval_cases k <;>
    simp [prepared,initialAssignments,cacheMap,List.range_succ,run,applyAssignment,
      destination,value,Function.update]

theorem paired_memory (s : MachineState) : (paired s).memory=s.memory :=
  run_memory pairAssignments {s with pc:=0}

theorem paired_reals (s : MachineState) : (paired s).registers=s.registers :=
  run_reals pairAssignments {s with pc:=0}

theorem paired_frame (s : MachineState) (i : ℕ) (hi : i < 50100 ∨ 50109 ≤ i) :
    (paired s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [pairAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem paired_values (s : MachineState) (hz : s.indices 126090=0) :
    (paired s).indices 50100=s.indices 126000 ∧ (paired s).indices 50101=0 ∧
    (paired s).indices 50102=s.indices 120004 ∧ (paired s).indices 50103=s.indices 126022 ∧
    (paired s).indices 50104=s.indices 126022 ∧ (paired s).indices 50105=s.indices 126022 ∧
    (paired s).indices 50106=s.indices 110012 ∧ (paired s).indices 50107=s.indices 110013 ∧
    (paired s).indices 50108=s.indices 126022 := by
  simp [paired,pairAssignments,run,applyAssignment,destination,value,Function.update,hz]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory :=
  run_memory finishAssignments {s with pc:=0}

theorem finished_reals (s : MachineState) : (finished s).registers=s.registers :=
  run_reals finishAssignments {s with pc:=0}

theorem finished_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i < 126000 ∨ 126200 ≤ i) : (finished s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hn : i∉finishAssignments.map destination := by
    simp [finishAssignments,List.range_succ,destination]
    omega
  exact fun he=>hn (List.mem_map.mpr ⟨a,ha,he.symm⟩)

theorem finished_values (s : MachineState) (hz : s.indices 126090=0) :
    (finished s).indices 126150=s.indices 15 ∧ (finished s).indices 126151=s.indices 16 ∧
    (finished s).indices 126152=s.indices 17 ∧ (finished s).indices 126153=s.indices 18 ∧
    (finished s).indices 0=s.indices 126000 ∧ (finished s).indices 1=s.indices 126001 ∧
    (finished s).indices 2=s.indices 126002 ∧ (finished s).indices 4500=s.indices 126045 ∧
    (finished s).indices 31=s.indices 18 := by
  simp [finished,finishAssignments,List.range_succ,run,applyAssignment,
    destination,value,Function.update,hz]

theorem finished_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35)
    (h31 : i≠31) (hz : s.indices 126090=0) :
    (finished s).indices i=s.indices (126115+(i-15)) := by
  interval_cases i <;>
    simp_all [finished,finishAssignments,List.range_succ,run,applyAssignment,
      destination,value,Function.update]

end NLARootFirstIndividualPencil
end
