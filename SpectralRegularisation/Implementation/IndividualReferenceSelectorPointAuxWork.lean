module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointProgramWork

@[expose] public section

/-! Exact small branch/update kernels used by the actual point loop.
The minimum branch preserves equality and every scalar outside REAL8. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointAux
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorPointProgram

def seeded (s : MachineState) : MachineState :=
  {s with
    pc:=2
    indices:=Function.update s.indices 114110 0
    registers:=Function.update s.registers 8 (s.registers 9)}

def minimized (s : MachineState) : MachineState :=
  {s with
    pc:=2
    registers:=Function.update s.registers 8 (min (s.registers 8) (s.registers 9))}

def advanced (s : MachineState) : MachineState :=
  {s with
    pc:=1
    indices:=Function.update s.indices 114110 (s.indices 114110+1)}

theorem seed_correct (s : MachineState) (hp : s.pc=0) :
    execute seedProgram 2 s=some (seeded s) := by
  simp [execute,step,seedProgram,hp,seeded]

theorem seed_halted (s : MachineState) : Halted seedProgram (seeded s) := by
  simp [Halted,seedProgram,seeded]

theorem min_correct (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,ticks ≤ 2 ∧ execute minProgram ticks s=some (minimized s) := by
  by_cases h : s.registers 9<s.registers 8
  · refine ⟨2,by omega,?_⟩
    simp [execute,step,minProgram,hp,minimized,h,min_eq_right h.le]
  · have hLe : s.registers 8 ≤ s.registers 9 := le_of_not_gt h
    refine ⟨1,by omega,?_⟩
    simp [execute,step,minProgram,hp,minimized,h,min_eq_left hLe]

theorem min_halted (s : MachineState) : Halted minProgram (minimized s) := by
  simp [Halted,minProgram,minimized]

theorem advance_correct (s : MachineState) (hp : s.pc=0) (hOne : s.indices 114131=1) :
    execute advanceProgram 1 s=some (advanced s) := by
  simp [execute,step,advanceProgram,hp,hOne,advanced]

theorem advance_halted (s : MachineState) : Halted advanceProgram (advanced s) := by
  simp [Halted,advanceProgram,advanced]

theorem seed_values (s : MachineState) : (seeded s).indices 114110=0 ∧
    (seeded s).registers 8=s.registers 9 ∧ (seeded s).memory=s.memory := by
  simp [seeded]

theorem min_values (s : MachineState) : (minimized s).registers 8=min (s.registers 8) (s.registers 9) ∧
    (minimized s).indices=s.indices ∧ (minimized s).memory=s.memory := by
  simp [minimized]

theorem advance_values (s : MachineState) : (advanced s).indices 114110=s.indices 114110+1 ∧
    (advanced s).registers=s.registers ∧ (advanced s).memory=s.memory := by
  simp [advanced]

end NLAIndividualReferenceSelectorPointAux
end
