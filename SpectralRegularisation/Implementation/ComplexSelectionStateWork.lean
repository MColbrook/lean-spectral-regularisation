module

public import SpectralRegularisation.Implementation.ComplexSelectionProgramWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Register and exact complete-word effects of the executed selection phases. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionState
open DeterministicSpectralRegularisation NLAComplexSelectionProgram
  NLAComplexSelectionMemory

def IndexFrame (s t : MachineState) : Prop :=
  ∀ i,(i < 97100 ∨ 97192 < i) → t.indices i=s.indices i

def RealFrame (s t : MachineState) : Prop :=
  ∀ i,(i < 180 ∨ 185 < i) → t.registers i=s.registers i

theorem ready_frames (s : MachineState) : IndexFrame s (ready s) ∧ RealFrame s (ready s) := by
  constructor
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠97100),
      Function.update_of_ne (by omega : i≠97190),
      Function.update_of_ne (by omega : i≠97191),
      Function.update_of_ne (by omega : i≠97192)]
  · intro i hi
    rfl

theorem prepared_frames (s : MachineState) :
    IndexFrame s (prepared s) ∧ RealFrame s (prepared s) := by
  constructor
  · intro i hi
    simp [prepared,Function.update_of_ne (by omega : i≠97101),
      Function.update_of_ne (by omega : i≠97102),
      Function.update_of_ne (by omega : i≠97103)]
  · intro i hi
    simp [prepared,Function.update_of_ne (by omega : i≠180)]

theorem scanBody_frames (s : MachineState) :
    IndexFrame s (scanBody s) ∧ RealFrame s (scanBody s) := by
  constructor
  · intro i hi
    unfold scanBody
    dsimp only
    split_ifs <;>
      simp [Function.update_of_ne (by omega : i≠97101),
        Function.update_of_ne (by omega : i≠97102),
        Function.update_of_ne (by omega : i≠97104)]
  · intro i hi
    unfold scanBody
    dsimp only
    split_ifs <;>
      simp [Function.update_of_ne (by omega : i≠180),
        Function.update_of_ne (by omega : i≠181)]

theorem swapped_frames (s : MachineState) :
    IndexFrame s (swapped s) ∧ RealFrame s (swapped s) := by
  constructor
  · intro i hi
    simp [swapped,Function.update_of_ne (by omega : i≠97100),
      Function.update_of_ne (by omega : i≠97105),
      Function.update_of_ne (by omega : i≠97106),
      Function.update_of_ne (by omega : i≠97107)]
  · intro i hi
    simp [swapped,Function.update_of_ne (by omega : i≠182),
      Function.update_of_ne (by omega : i≠183),
      Function.update_of_ne (by omega : i≠184),
      Function.update_of_ne (by omega : i≠185)]

theorem ready_values (s : MachineState) :
    (ready s).pc=4 ∧ (ready s).indices 97100=0 ∧
    (ready s).indices 97190=0 ∧ (ready s).indices 97191=1 ∧
    (ready s).indices 97192=2 ∧ (ready s).memory=s.memory := by
  simp [ready]

theorem prepared_values (s : MachineState) :
    (prepared s).pc=10 ∧ (prepared s).indices 97100=s.indices 97100 ∧
    (prepared s).indices 97101=s.indices 97100+1 ∧
    (prepared s).indices 97102=s.indices 97100 ∧
    (prepared s).indices 97103=s.indices 96002+2*s.indices 97100 ∧
    (prepared s).registers 180=(word s.memory (s.indices 96002) (s.indices 97100)).re ∧
    (prepared s).memory=s.memory ∧
    (prepared s).indices 97190=s.indices 97190 ∧
    (prepared s).indices 97191=s.indices 97191 ∧
    (prepared s).indices 97192=s.indices 97192 := by
  simp [prepared,word]

theorem scanBody_values (s : MachineState) :
    (scanBody s).pc=10 ∧ (scanBody s).indices 97100=s.indices 97100 ∧
    (scanBody s).indices 97101=s.indices 97101+1 ∧
    (scanBody s).indices 97102=
      (if candidate s<s.registers 180 then s.indices 97101 else s.indices 97102) ∧
    (scanBody s).registers 180=
      (if candidate s<s.registers 180 then candidate s else s.registers 180) ∧
    (scanBody s).indices 97103=s.indices 97103 ∧
    (scanBody s).memory=s.memory ∧
    (scanBody s).indices 97190=s.indices 97190 ∧
    (scanBody s).indices 97191=s.indices 97191 ∧
    (scanBody s).indices 97192=s.indices 97192 := by
  unfold scanBody
  dsimp only
  split_ifs <;> simp

theorem swapped_values (s : MachineState) :
    (swapped s).pc=4 ∧ (swapped s).indices 97100=s.indices 97100+1 ∧
    (swapped s).indices 97190=s.indices 97190 ∧
    (swapped s).indices 97191=s.indices 97191 ∧
    (swapped s).indices 97192=s.indices 97192 := by
  simp [swapped]

theorem swapped_memory (s : MachineState)
    (hp : s.indices 97103=s.indices 96002+2*s.indices 97100) :
    (swapped s).memory=
      swapMemory s.memory (s.indices 96002) (s.indices 97100) (s.indices 97102) := by
  simp [swapped,swapMemory,putWord,word,hp]

theorem IndexFrame.trans {a b c : MachineState}
    (hab : IndexFrame a b) (hbc : IndexFrame b c) : IndexFrame a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

theorem RealFrame.trans {a b c : MachineState}
    (hab : RealFrame a b) (hbc : RealFrame b c) : RealFrame a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

end NLAComplexSelectionState
end
