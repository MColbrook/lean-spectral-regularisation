module

public import SpectralRegularisation.Implementation.RootSeedHessenbergPairProgramWork
public import SpectralRegularisation.Implementation.RootComplexPairMixTraceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootComplexPairMix

def capture0 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48008 0
  let i:=Function.update i 48009 2
  let i:=Function.update i 48014 1
  {s with pc:=3,indices:=i,registers:=r}

theorem capture0_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 3 s=some (capture0 s) := by
  simp [execute,step,captureProgram,capture0,hpc]

def capture1 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48000 (i 0 + i 48008)
  let i:=Function.update i 48001 (i 15 + i 48008)
  let i:=Function.update i 48002 (i 16 + i 48008)
  let i:=Function.update i 48003 (i 17 + i 48008)
  {s with pc:=7,indices:=i,registers:=r}

theorem capture1_execute (s : MachineState) (hpc : s.pc=3) :
    execute captureProgram 4 s=some (capture1 s) := by
  simp [execute,step,captureProgram,capture1,hpc]

def capture2 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48004 (i 18 + i 48008)
  let i:=Function.update i 48005 (i 19 + i 48008)
  let i:=Function.update i 48006 (i 20 + i 48008)
  let i:=Function.update i 48007 (i 21 + i 48008)
  {s with pc:=11,indices:=i,registers:=r}

theorem capture2_execute (s : MachineState) (hpc : s.pc=7) :
    execute captureProgram 4 s=some (capture2 s) := by
  simp [execute,step,captureProgram,capture2,hpc]

def capture3 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48010 (i 48000 * i 48006)
  let i:=Function.update i 48010 (i 48010 + i 48005)
  let i:=Function.update i 48010 (i 48009 * i 48010)
  let i:=Function.update i 48010 (i 48001 + i 48010)
  let r:=Function.update r 0 (s.memory (i 48010))
  let i:=Function.update i 48010 (i 48010 + i 48014)
  let r:=Function.update r 1 (s.memory (i 48010))
  {s with pc:=18,indices:=i,registers:=r}

theorem capture3_execute (s : MachineState) (hpc : s.pc=11) :
    execute captureProgram 7 s=some (capture3 s) := by
  simp [execute,step,captureProgram,capture3,hpc]

def capture4 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 48010 (i 48000 * i 48007)
  let i:=Function.update i 48010 (i 48010 + i 48005)
  let i:=Function.update i 48010 (i 48009 * i 48010)
  let i:=Function.update i 48010 (i 48001 + i 48010)
  let r:=Function.update r 2 (s.memory (i 48010))
  let i:=Function.update i 48010 (i 48010 + i 48014)
  let r:=Function.update r 3 (s.memory (i 48010))
  {s with pc:=25,indices:=i,registers:=r}

theorem capture4_execute (s : MachineState) (hpc : s.pc=18) :
    execute captureProgram 7 s=some (capture4 s) := by
  simp [execute,step,captureProgram,capture4,hpc]

def capture5 (s : MachineState) : MachineState :=
  let i:=s.indices
  let r:=s.registers
  let i:=Function.update i 0 (i 48004 + i 48008)
  {s with pc:=26,indices:=i,registers:=r}

theorem capture5_execute (s : MachineState) (hpc : s.pc=25) :
    execute captureProgram 1 s=some (capture5 s) := by
  simp [execute,step,captureProgram,capture5,hpc]

end NLARootSeedHessenbergPair
end
