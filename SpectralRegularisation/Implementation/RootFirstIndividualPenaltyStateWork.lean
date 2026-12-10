module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyDataWork

@[expose] public section

/-! Ordinary preparation/restoration effects. All saved caller metadata is
computed by literal SSA instructions before the actual memory-clear loop. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory :=
  run_memory prepareAssignments {s with pc:=0}

theorem prepared_reals (s : MachineState) : (prepared s).registers=s.registers :=
  run_reals prepareAssignments {s with pc:=0}

theorem prepared_frame (s : MachineState) (i : ℕ)
    (hi : i∉[124090,124092,124000,124001,124002,124015,124016,124010,124011,124012,0,16]) :
    (prepared s).indices i=s.indices i := by
  change (run prepareAssignments {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  simp only [prepareAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> intro he <;> apply hi <;> simp [he]

theorem prepared_values (s : MachineState) :
    (prepared s).indices 124090=0 ∧ (prepared s).indices 124092=2 ∧
    (prepared s).indices 124000=s.indices 0 ∧
    (prepared s).indices 124001=s.indices 1 ∧ (prepared s).indices 124002=s.indices 2 ∧
    (prepared s).indices 124015=s.indices 15 ∧ (prepared s).indices 124016=s.indices 16 ∧
    (prepared s).indices 124010=s.indices 31 ∧
    (prepared s).indices 124011=s.indices 0*s.indices 0 ∧
    (prepared s).indices 124012=2*(s.indices 0*s.indices 0) ∧
    (prepared s).indices 0=2*(s.indices 0*s.indices 0) ∧
    (prepared s).indices 16=s.indices 31 := by
  simp [prepared,prepareAssignments,run,applyAssignment,destination,value,Function.update,Nat.mul_comm]

theorem restored_memory (s : MachineState) : (restored s).memory=s.memory :=
  run_memory restoreAssignments {s with pc:=0}

theorem restored_reals (s : MachineState) : (restored s).registers=s.registers :=
  run_reals restoreAssignments {s with pc:=0}

theorem restored_frame (s : MachineState) (i : ℕ)
    (hi : i∉[0,1,2,15,16,31,118000,118001,118002]) :
    (restored s).indices i=s.indices i := by
  change (run restoreAssignments {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro a ha
  simp only [restoreAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> intro he <;> apply hi <;> simp [he]

theorem restored_values (s : MachineState) (hz : s.indices 124090=0) :
    (restored s).indices 0=s.indices 124000 ∧
    (restored s).indices 1=s.indices 124001 ∧ (restored s).indices 2=s.indices 124002 ∧
    (restored s).indices 15=s.indices 124015 ∧ (restored s).indices 16=s.indices 124016 ∧
    (restored s).indices 31=s.indices 124010+s.indices 124012 ∧
    (restored s).indices 118000=s.indices 124010 ∧
    (restored s).indices 118001=s.indices 110010 ∧ (restored s).indices 118002=s.indices 110011 := by
  simp [restored,restoreAssignments,run,applyAssignment,destination,value,Function.update,hz]

end NLARootFirstIndividualPenalty
end
