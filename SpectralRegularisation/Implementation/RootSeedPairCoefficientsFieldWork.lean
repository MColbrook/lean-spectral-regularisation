module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsProgramWork
public import SpectralRegularisation.Implementation.RootComplexPairMixTraceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation

def zero0 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 60 (1)
  let r:=Function.update r 61 (0)
  let r:=Function.update r 62 (0)
  let r:=Function.update r 63 (0)
  let r:=Function.update r 64 (0)
  let r:=Function.update r 65 (0)
  let r:=Function.update r 66 (1)
  let r:=Function.update r 67 (0)
  {s with pc:=10,registers:=r}

theorem zero0_execute (s : MachineState) (hpc : s.pc=2) :
    execute coefficientProgram 8 s=some (zero0 s) := by
  simp [execute,step,coefficientProgram,zero0,hpc]

def zero1 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 68 (1)
  let r:=Function.update r 69 (0)
  let r:=Function.update r 70 (0)
  let r:=Function.update r 71 (0)
  let r:=Function.update r 72 (0)
  let r:=Function.update r 73 (0)
  let r:=Function.update r 74 (1)
  let r:=Function.update r 75 (0)
  {s with pc:=18,registers:=r}

theorem zero1_execute (s : MachineState) (hpc : s.pc=10) :
    execute coefficientProgram 8 s=some (zero1 s) := by
  simp [execute,step,coefficientProgram,zero1,hpc]

def positive0 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 60 (r 10)
  let r:=Function.update r 61 (r 76 - r 11)
  let r:=Function.update r 62 (r 12)
  let r:=Function.update r 63 (r 76 - r 13)
  {s with pc:=23,registers:=r}

theorem positive0_execute (s : MachineState) (hpc : s.pc=19) :
    execute coefficientProgram 4 s=some (positive0 s) := by
  simp [execute,step,coefficientProgram,positive0,hpc]

def positive1 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 64 (r 76 - r 12)
  let r:=Function.update r 65 (r 76 - r 13)
  let r:=Function.update r 66 (r 10)
  let r:=Function.update r 67 (r 11)
  {s with pc:=27,registers:=r}

theorem positive1_execute (s : MachineState) (hpc : s.pc=23) :
    execute coefficientProgram 4 s=some (positive1 s) := by
  simp [execute,step,coefficientProgram,positive1,hpc]

def positive2 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 77 (r 14 * r 14)
  let r:=Function.update r 78 (r 77 / r 9)
  {s with pc:=29,registers:=r}

theorem positive2_execute (s : MachineState) (hpc : s.pc=27) (hq : s.registers 9≠0) :
    execute coefficientProgram 2 s=some (positive2 s) := by
  simp [execute,step,coefficientProgram,positive2,hpc,hq]

def positive3 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 68 (r 78 * r 10)
  let r:=Function.update r 69 (r 78 * r 11)
  let r:=Function.update r 70 (r 78 * r 64)
  let r:=Function.update r 71 (r 78 * r 13)
  {s with pc:=33,registers:=r}

theorem positive3_execute (s : MachineState) (hpc : s.pc=29) :
    execute coefficientProgram 4 s=some (positive3 s) := by
  simp [execute,step,coefficientProgram,positive3,hpc]

def positive4 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 72 (r 78 * r 12)
  let r:=Function.update r 73 (r 78 * r 13)
  let r:=Function.update r 74 (r 78 * r 10)
  let r:=Function.update r 75 (r 78 * r 61)
  {s with pc:=37,registers:=r}

theorem positive4_execute (s : MachineState) (hpc : s.pc=33) :
    execute coefficientProgram 4 s=some (positive4 s) := by
  simp [execute,step,coefficientProgram,positive4,hpc]

theorem zero_header_execute (s : MachineState) (hpc : s.pc=0) (hz : s.registers 16=0) :
    execute coefficientProgram 2 s=some (preparedCoefficients s 2) := by
  simp [execute,step,coefficientProgram,preparedCoefficients,hpc,hz]

theorem positive_header_execute (s : MachineState) (hpc : s.pc=0) (hz : s.registers 16≠0) :
    execute coefficientProgram 2 s=some (preparedCoefficients s 19) := by
  simp [execute,step,coefficientProgram,preparedCoefficients,hpc,hz]

end NLARootSeedPairCoefficients
end
