module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Raw natural-register marshalling for the initial old-pole scans.
No matrix, norm, scalar, dimension-specific program or trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleScaleInputs
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments : List Assignment := [
  .literal 106090 0,.add 106000 0 106090,
  .add 106001 91088 106090,.add 106002 91089 106090]

def switchAssignments : List Assignment := [.add 106001 106002 106090]

theorem assignment_lengths : saveAssignments.length=4 ∧ switchAssignments.length=1 := by
  exact ⟨rfl,rfl⟩

theorem save_values (s : MachineState) :
    (run saveAssignments s).indices 106000=s.indices 0 ∧
      (run saveAssignments s).indices 106001=s.indices 91088 ∧
      (run saveAssignments s).indices 106002=s.indices 91089 ∧
      (run saveAssignments s).indices 106090=0 := by
  simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_frame (s : MachineState) (i : ℕ) (hi : i < 106000 ∨ 107000 ≤ i) :
    (run saveAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [saveAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem switch_source (s : MachineState) (hz : s.indices 106090=0) :
    (run switchAssignments s).indices 106001=s.indices 106002 := by
  simp [switchAssignments,run,applyAssignment,destination,value,hz]

theorem switch_frame (s : MachineState) (i : ℕ) (hi : i≠106001) :
    (run switchAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [switchAssignments,List.mem_singleton] at ha
  subst a
  exact hi

end NLARootOldPoleScaleInputs
end
