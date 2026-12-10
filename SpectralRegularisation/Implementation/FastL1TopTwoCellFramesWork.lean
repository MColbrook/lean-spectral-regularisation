module

public import SpectralRegularisation.Implementation.FastL1TopTwoCellMachineWork
public import SpectralRegularisation.Implementation.FastL1TopTwoCellDataWork

@[expose] public section

/-! Exact addresses, heap effects and frames for the executed cell code.
All stored boundary fields0..2 remain outside the written six-word span. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoCellFrames
open DeterministicSpectralRegularisation NLAFastL1TopTwoCellMachine NLAFastL1TopTwoCellData

theorem ready_addresses (s : MachineState) :
    (readyState s).indices 114411=s.indices 114410+3 ∧
    (readyState s).indices 114412=s.indices 114410+4 ∧
    (readyState s).indices 114413=s.indices 114410+5 ∧
    (readyState s).indices 114414=s.indices 114410+6 ∧
    (readyState s).indices 114415=s.indices 114410+7 ∧
    (readyState s).indices 114416=s.indices 114410+8 := by simp [readyState]

theorem ready_values (s : MachineState) :
    (readyState s).registers 0=s.memory (s.indices 114410+3) ∧
    (readyState s).registers 1=s.memory (s.indices 114410+4) ∧
    (readyState s).registers 2=s.memory (s.indices 114410+5) ∧
    (readyState s).registers 3=s.memory (s.indices 114410+6) ∧
    (readyState s).registers 4=s.memory (s.indices 114410+7) ∧
    (readyState s).registers 5=s.memory (s.indices 114410+8) ∧
    (readyState s).registers 6=s.registers 6 ∧ (readyState s).registers 7=s.registers 7 ∧
    (readyState s).registers 8=0 ∧ (readyState s).registers 9=1 := by simp [readyState]

theorem ready_index_frame (s : MachineState) (i : ℕ) (hi : i<114411 ∨ 114419 ≤ i) :
    (readyState s).indices i=s.indices i := by
  have h411 : i≠114411:=by omega
  have h412 : i≠114412:=by omega
  have h413 : i≠114413:=by omega
  have h414 : i≠114414:=by omega
  have h415 : i≠114415:=by omega
  have h416 : i≠114416:=by omega
  have h417 : i≠114417:=by omega
  have h418 : i≠114418:=by omega
  simp only [readyState,Function.update_of_ne h411,Function.update_of_ne h412,
    Function.update_of_ne h413,Function.update_of_ne h414,Function.update_of_ne h415,
    Function.update_of_ne h416,Function.update_of_ne h417,Function.update_of_ne h418]

theorem ready_real_frame (s : MachineState) (i : ℕ) (hi : 10 ≤ i) :
    (readyState s).registers i=s.registers i := by
  have h0 : i≠0:=by omega
  have h1 : i≠1:=by omega
  have h2 : i≠2:=by omega
  have h3 : i≠3:=by omega
  have h4 : i≠4:=by omega
  have h5 : i≠5:=by omega
  have h8 : i≠8:=by omega
  have h9 : i≠9:=by omega
  simp only [readyState,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne h5,Function.update_of_ne h8,Function.update_of_ne h9]

theorem empty_memory (s : MachineState) (pc : ℕ) :
    (emptyState {readyState s with pc:=pc}).memory=
      putEmpty s.memory (s.indices 114410) (s.registers 6) (s.registers 7) := by
  simp [emptyState,readyState,putEmpty]

theorem promote_memory (s : MachineState) (pc : ℕ) :
    (promoteState {readyState s with pc:=pc}).memory=
      putPromote s.memory (s.indices 114410) (s.registers 6) (s.registers 7) := by
  simp [promoteState,readyState,putPromote]

theorem second_memory (s : MachineState) (pc : ℕ) :
    (secondState {readyState s with pc:=pc}).memory=
      putSecond s.memory (s.indices 114410) (s.registers 6) (s.registers 7) := by
  simp [secondState,readyState,putSecond]

end NLAFastL1TopTwoCellFrames
end
