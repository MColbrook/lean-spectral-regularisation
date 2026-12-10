module

public import SpectralRegularisation.Implementation.ComplexShiftProgramWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Exact complete-word effects and preserved registers of additive jitter. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexShiftState
open DeterministicSpectralRegularisation NLAComplexShiftProgram NLAComplexSelectionMemory

def IndexFrame (s t : MachineState) : Prop :=
  ∀ i,(i < 97000 ∨ 97007 < i) → t.indices i=s.indices i

def RealFrame (s t : MachineState) : Prop :=
  ∀ i,(i < 192 ∨ 194 < i) → t.registers i=s.registers i

theorem ready_frames (s : MachineState) : IndexFrame s (ready s) ∧ RealFrame s (ready s) := by
  constructor
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠97000),
      Function.update_of_ne (by omega : i≠97001),Function.update_of_ne (by omega : i≠97002),
      Function.update_of_ne (by omega : i≠97003),Function.update_of_ne (by omega : i≠97004),
      Function.update_of_ne (by omega : i≠97005)]
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠192)]

theorem body_frames (s : MachineState) : IndexFrame s (bodyResult s) ∧ RealFrame s (bodyResult s) := by
  constructor
  · intro i hi
    simp [bodyResult,Function.update_of_ne (by omega : i≠97000),
      Function.update_of_ne (by omega : i≠97001),Function.update_of_ne (by omega : i≠97002),
      Function.update_of_ne (by omega : i≠97006),Function.update_of_ne (by omega : i≠97007)]
  · intro i hi
    simp [bodyResult,Function.update_of_ne (by omega : i≠192),
      Function.update_of_ne (by omega : i≠193),Function.update_of_ne (by omega : i≠194)]

theorem ready_values (s : MachineState) :
    (ready s).pc=7 ∧ (ready s).indices 97000=0 ∧
    (ready s).indices 97001=s.indices 96002 ∧
    (ready s).indices 97002=s.indices 96003 ∧
    (ready s).indices 97004=1 ∧ (ready s).indices 97005=2 ∧
    (ready s).registers 192=0 ∧ (ready s).memory=s.memory := by
  simp [ready]

theorem body_values (s : MachineState) :
    (bodyResult s).pc=7 ∧
    (bodyResult s).indices 97000=s.indices 97000+1 ∧
    (bodyResult s).indices 97001=s.indices 97001+2 ∧
    (bodyResult s).indices 97002=s.indices 97002+2 ∧
    (bodyResult s).indices 97004=s.indices 97004 ∧
    (bodyResult s).indices 97005=s.indices 97005 ∧
    (bodyResult s).registers 192=s.registers 192+s.registers 190 ∧
    (bodyResult s).registers 190=s.registers 190 := by
  simp [bodyResult]

theorem body_memory (s : MachineState) :
    (bodyResult s).memory=putWord s.memory (s.indices 97002) 0
      (word s.memory (s.indices 97001) 0+(s.registers 192:ℂ)) := by
  simp [bodyResult,putWord,word,Complex.add_re,Complex.add_im]

theorem body_memory_at (s : MachineState) (source destination j : ℕ)
    (hs : s.indices 97001=source+2*j) (hd : s.indices 97002=destination+2*j) :
    (bodyResult s).memory=putWord s.memory destination j
      (word s.memory source j+(s.registers 192:ℂ)) := by
  rw [body_memory,hs,hd]
  simp only [word,putWord,Nat.mul_zero,Nat.add_zero]

theorem body_memory_outside (s : MachineState) (x : ℕ)
    (hx : x < s.indices 97002 ∨ s.indices 97002+2 ≤ x) :
    (bodyResult s).memory x=s.memory x := by
  rw [body_memory]
  exact putWord_outside _ _ _ _ _ (by omega) (by omega)

theorem IndexFrame.trans {a b c : MachineState}
    (hab : IndexFrame a b) (hbc : IndexFrame b c) : IndexFrame a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

theorem RealFrame.trans {a b c : MachineState}
    (hab : RealFrame a b) (hbc : RealFrame b c) : RealFrame a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

end NLAComplexShiftState
end
