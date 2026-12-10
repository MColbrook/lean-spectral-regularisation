module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationExecutionWork

@[expose] public section

/-! Ordinary index instructions connect the physical candidate ABI (15,16)
to the existing column normalizer. Four caller metadata values are saved
before reuse and restored after normalization. No REAL word or array changes.
The fresh 122000 bank is private to this caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationMarshal
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA

def prepareAssignments : List Assignment := [
  .literal 122090 0,
  .add 122084 91084 122090,.add 122085 91085 122090,
  .add 122001 1 122090,.add 122002 2 122090,
  .add 91084 15 122090,.add 91085 16 122090]

def finishAssignments : List Assignment := [
  .add 1 122001 122090,.add 2 122002 122090,
  .add 91084 122084 122090,.add 91085 122085 122090]

def prepared (s : MachineState) : MachineState := run prepareAssignments {s with pc:=0}

def finished (s : MachineState) : MachineState := run finishAssignments {s with pc:=0}

theorem lengths : prepareAssignments.length=7 ∧ finishAssignments.length=4 := by decide

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory :=
  run_memory prepareAssignments {s with pc:=0}

theorem prepared_reals (s : MachineState) : (prepared s).registers=s.registers :=
  run_reals prepareAssignments {s with pc:=0}

theorem prepared_frame (s : MachineState) (i : ℕ)
    (hi : i ∉ [122090,122084,122085,122001,122002,91084,91085]) :
    (prepared s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [prepareAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> intro heq <;> apply hi <;> simp [heq]

theorem prepared_values (s : MachineState) :
    (prepared s).indices 0=s.indices 0 ∧
    (prepared s).indices 1=s.indices 1 ∧ (prepared s).indices 2=s.indices 2 ∧
    (prepared s).indices 31=s.indices 31 ∧ (prepared s).indices 4500=s.indices 4500 ∧
    (prepared s).indices 91084=s.indices 15 ∧ (prepared s).indices 91085=s.indices 16 ∧
    (prepared s).indices 122090=0 ∧
    (prepared s).indices 122084=s.indices 91084 ∧ (prepared s).indices 122085=s.indices 91085 ∧
    (prepared s).indices 122001=s.indices 1 ∧ (prepared s).indices 122002=s.indices 2 := by
  simp [prepared,prepareAssignments,run,applyAssignment,destination,value,Function.update]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory :=
  run_memory finishAssignments {s with pc:=0}

theorem finished_reals (s : MachineState) : (finished s).registers=s.registers :=
  run_reals finishAssignments {s with pc:=0}

theorem finished_frame (s : MachineState) (i : ℕ)
    (hi : i ∉ [1,2,91084,91085]) : (finished s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [finishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> intro heq <;> apply hi <;> simp [heq]

theorem finished_values (s : MachineState) (hz : s.indices 122090=0) :
    (finished s).indices 1=s.indices 122001 ∧ (finished s).indices 2=s.indices 122002 ∧
    (finished s).indices 91084=s.indices 122084 ∧ (finished s).indices 91085=s.indices 122085 := by
  simp [finished,finishAssignments,run,applyAssignment,destination,value,Function.update,hz]

end NLARootCandidateNormalizationMarshal
end
