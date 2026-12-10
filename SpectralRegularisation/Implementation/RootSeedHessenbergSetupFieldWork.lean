module

public import SpectralRegularisation.Implementation.RootSeedHessenbergPairProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

def saveLeftState (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let r:=Function.update r 80 (r 60)
  let r:=Function.update r 81 (r 61)
  let r:=Function.update r 82 (r 62)
  let r:=Function.update r 83 (r 63)
  let r:=Function.update r 84 (r 64)
  let r:=Function.update r 85 (r 65)
  let r:=Function.update r 86 (r 66)
  let r:=Function.update r 87 (r 67)
  {s with pc:=8,indices:=i,registers:=r}

theorem saveLeft_execute (s : MachineState) (hpc : s.pc=0) :
    execute (saveLeftProgram) 8 s=some (saveLeftState s) ∧ Halted (saveLeftProgram) (saveLeftState s) := by
  constructor
  · simp [execute,step,saveLeftProgram,saveLeftState,hpc]
  · simp [Halted,saveLeftProgram,saveLeftState]

def transposeRightState (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let r:=Function.update r 60 (r 68)
  let r:=Function.update r 61 (r 69)
  let r:=Function.update r 62 (r 72)
  let r:=Function.update r 63 (r 73)
  let r:=Function.update r 64 (r 70)
  let r:=Function.update r 65 (r 71)
  let r:=Function.update r 66 (r 74)
  let r:=Function.update r 67 (r 75)
  {s with pc:=8,indices:=i,registers:=r}

theorem transposeRight_execute (s : MachineState) (hpc : s.pc=0) :
    execute (transposeRightProgram) 8 s=some (transposeRightState s) ∧ Halted (transposeRightProgram) (transposeRightState s) := by
  constructor
  · simp [execute,step,transposeRightProgram,transposeRightState,hpc]
  · simp [Halted,transposeRightProgram,transposeRightState]

def rowSetupState (baseRegister : ℕ) (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48010 (i 48000 * i 48006)
  let i:=Function.update i 48010 (i 48009 * i 48010)
  let i:=Function.update i 15 (i baseRegister + i 48010)
  let i:=Function.update i 48010 (i 48000 * i 48007)
  let i:=Function.update i 48010 (i 48009 * i 48010)
  let i:=Function.update i 16 (i baseRegister + i 48010)
  let i:=Function.update i 0 (i 48000 + i 48008)
  let i:=Function.update i 17 (i 48009 + i 48008)
  {s with pc:=8,indices:=i,registers:=r}

theorem rowSetup_execute (baseRegister : ℕ) (s : MachineState) (hpc : s.pc=0) :
    execute (rowSetupProgram baseRegister) 8 s=some (rowSetupState baseRegister s) ∧ Halted (rowSetupProgram baseRegister) (rowSetupState baseRegister s) := by
  constructor
  · simp [execute,step,rowSetupProgram,rowSetupState,hpc]
  · simp [Halted,rowSetupProgram,rowSetupState]

def columnSetupState (baseRegister : ℕ) (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48010 (i 48009 * i 48006)
  let i:=Function.update i 15 (i baseRegister + i 48010)
  let i:=Function.update i 48010 (i 48009 * i 48007)
  let i:=Function.update i 16 (i baseRegister + i 48010)
  let i:=Function.update i 0 (i 48000 + i 48008)
  let i:=Function.update i 17 (i 48009 * i 48000)
  {s with pc:=6,indices:=i,registers:=r}

theorem columnSetup_execute (baseRegister : ℕ) (s : MachineState) (hpc : s.pc=0) :
    execute (columnSetupProgram baseRegister) 6 s=some (columnSetupState baseRegister s) ∧ Halted (columnSetupProgram baseRegister) (columnSetupState baseRegister s) := by
  constructor
  · simp [execute,step,columnSetupProgram,columnSetupState,hpc]
  · simp [Halted,columnSetupProgram,columnSetupState]

def restoreState (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 0 (i 48000 + i 48008)
  let i:=Function.update i 15 (i 48001 + i 48008)
  let i:=Function.update i 16 (i 48002 + i 48008)
  let i:=Function.update i 17 (i 48003 + i 48008)
  let i:=Function.update i 18 (i 48004 + i 48008)
  let i:=Function.update i 19 (i 48005 + i 48008)
  let i:=Function.update i 20 (i 48006 + i 48008)
  let i:=Function.update i 21 (i 48007 + i 48008)
  {s with pc:=8,indices:=i,registers:=r}

theorem restore_execute (s : MachineState) (hpc : s.pc=0) :
    execute (restoreProgram) 8 s=some (restoreState s) ∧ Halted (restoreProgram) (restoreState s) := by
  constructor
  · simp [execute,step,restoreProgram,restoreState,hpc]
  · simp [Halted,restoreProgram,restoreState]

end NLARootSeedHessenbergPair
end
