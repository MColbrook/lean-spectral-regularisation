module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramProgramWork

@[expose] public section

/-! Exact states of the ordinary address, gather and loop-control code.
Each theorem counts actual instructions of the fixed physical GS kernels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedPhysicalGramProgram

def columnSetupState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 92020 (s.indices 92001+s.indices 92010*s.indices 92092))
      92021 (s.indices 92003+s.indices 92090))
      92022 (s.indices 92004+s.indices 92090)) 92023 0}

def columnRoundState (s : MachineState) : MachineState :=
  {s with
    pc := 14
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 92020 (s.indices 92020+s.indices 92007))
      92021 (s.indices 92021+2)) 92022 (s.indices 92022+2))
      92023 (s.indices 92023+1)
    registers := Function.update (Function.update s.registers
      180 (s.memory (s.indices 92020))) 181 (s.memory (s.indices 92020+1))
    memory := Function.update (Function.update (Function.update (Function.update
      s.memory (s.indices 92021) (s.memory (s.indices 92020)))
      (s.indices 92021+1) (s.memory (s.indices 92020+1)))
      (s.indices 92022) (s.memory (s.indices 92020)))
      (s.indices 92022+1) (s.memory (s.indices 92020+1))}

def innerSetupState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 92011 0)
      92012 (s.indices 92002+s.indices 92090)}

def projectionSetupState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 86000 (s.indices 92000+s.indices 92090))
      86001 (s.indices 92012+s.indices 92090))
      86002 (s.indices 92003+s.indices 92090))
      86003 (s.indices 92004+s.indices 92090)}

def innerAdvanceState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices
      92011 (s.indices 92011+s.indices 92091))
      92012 (s.indices 92012+s.indices 92007)}

def normalizationSetupState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 59000 (s.indices 92000+s.indices 92090))
      59001 (s.indices 92004+s.indices 92090)) 59002 1)
      59600 (s.indices 92002+s.indices 92010*s.indices 92007)}

def outerAdvanceState (s : MachineState) : MachineState :=
  {s with
    pc := 1
    indices := Function.update s.indices 92010 (s.indices 92010+s.indices 92091)}

theorem columnSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute columnSetup 5 s = some (columnSetupState s) ∧
      Halted columnSetup (columnSetupState s) := by
  simp [execute,step,columnSetup,hp,columnSetupState,Halted]

theorem columnRound_execution (s : MachineState) (hp : s.pc = 0)
    (hone : s.indices 92091 = 1) :
    execute columnRound 14 s = some (columnRoundState s) ∧
      Halted columnRound (columnRoundState s) := by
  simp [execute,step,columnRound,hp,hone,columnRoundState,Halted,Nat.add_assoc]
  funext i
  by_cases h0 : i = 92020 <;> by_cases h1 : i = 92021 <;>
    by_cases h2 : i = 92022 <;> by_cases h3 : i = 92023 <;> simp [h0,h1,h2,h3]

theorem innerSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute innerSetup 2 s = some (innerSetupState s) ∧
      Halted innerSetup (innerSetupState s) := by
  simp [execute,step,innerSetup,hp,innerSetupState,Halted]

theorem projectionSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute projectionSetup 4 s = some (projectionSetupState s) ∧
      Halted projectionSetup (projectionSetupState s) := by
  simp [execute,step,projectionSetup,hp,projectionSetupState,Halted]

theorem innerAdvance_execution (s : MachineState) (hp : s.pc = 0) :
    execute innerAdvance 2 s = some (innerAdvanceState s) ∧
      Halted innerAdvance (innerAdvanceState s) := by
  simp [execute,step,innerAdvance,hp,innerAdvanceState,Halted]

theorem normalizationSetup_execution (s : MachineState) (hp : s.pc = 0) :
    execute normalizationSetup 5 s = some (normalizationSetupState s) ∧
      Halted normalizationSetup (normalizationSetupState s) := by
  simp [execute,step,normalizationSetup,hp,normalizationSetupState,Halted]

theorem outerAdvance_execution (s : MachineState) (hp : s.pc = 0) :
    execute outerAdvance 1 s = some (outerAdvanceState s) ∧
      Halted outerAdvance (outerAdvanceState s) := by
  simp [execute,step,outerAdvance,hp,outerAdvanceState,Halted]

theorem save_values (s : MachineState) :
    (run saveAssignments s).indices 92000 = s.indices 0 ∧
      (run saveAssignments s).indices 92001 = s.indices 91060 ∧
      (run saveAssignments s).indices 92002 = s.indices 91070 ∧
      (run saveAssignments s).indices 92003 = s.indices 91070+(s.indices 0*s.indices 0)*2 ∧
      (run saveAssignments s).indices 92004 =
        s.indices 91070+(s.indices 0*s.indices 0)*2+s.indices 0*2 ∧
      (run saveAssignments s).indices 92005 =
        s.indices 91070+(s.indices 0*s.indices 0)*2+s.indices 0*2+s.indices 0*2 ∧
      (run saveAssignments s).indices 92007 = s.indices 0*2 ∧
      (run saveAssignments s).indices 92010 = 0 ∧
      (run saveAssignments s).indices 92090 = 0 ∧
      (run saveAssignments s).indices 92091 = 1 ∧
      (run saveAssignments s).indices 92092 = 2 := by
  simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_metadata (s : MachineState) (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 31) :
    (run saveAssignments s).indices (92100+i) = s.indices i := by
  interval_cases i <;> simp [saveAssignments,run,applyAssignment,destination,value]

theorem save_high_frame (s : MachineState) (i : ℕ)
    (hi : i < 92000 ∨ 93000 ≤ i) :
    (run saveAssignments s).indices i = s.indices i := by
  apply run_index_outside
  intro a ha
  simp [saveAssignments] at ha
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
    ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
    ha | ha | ha | ha | ha | ha <;> subst a <;> simp only [destination] <;> omega

theorem restore_metadata (s : MachineState) (hz : s.indices 92090 = 0)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 31) :
    (run restoreAssignments s).indices i = s.indices (92100+i) := by
  interval_cases i <;> simp [restoreAssignments,run,applyAssignment,destination,value,hz]

theorem restore_values (s : MachineState) (hz : s.indices 92090 = 0) :
    (run restoreAssignments s).indices 0 = s.indices 92100 ∧
      (run restoreAssignments s).indices 4500 = s.indices 92145 ∧
      (run restoreAssignments s).indices 91061 = s.indices 92002 ∧
      (run restoreAssignments s).indices 91062 = s.indices 92005 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,hz]

theorem restore_high_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i ≠ 91061) (hout' : i ≠ 91062) :
    (run restoreAssignments s).indices i = s.indices i := by
  apply run_index_outside
  intro a ha
  simp [restoreAssignments] at ha
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha |
    ha | ha | ha | ha | ha | ha | ha | ha | ha <;> subst a <;>
      simp only [destination] <;> omega

end NLARootSeedPhysicalGramState
end
