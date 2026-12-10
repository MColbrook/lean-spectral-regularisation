module

public import SpectralRegularisation.Implementation.RootComplexPairMixProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

def field0 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 60 * r 0)
  let r:=Function.update r 9 (r 61 * r 1)
  let r:=Function.update r 4 (r 8 - r 9)
  let r:=Function.update r 8 (r 60 * r 1)
  let r:=Function.update r 9 (r 61 * r 0)
  let r:=Function.update r 5 (r 8 + r 9)
  {s with pc:=18,registers:=r}

theorem field0_execute (s : MachineState) (hpc : s.pc=12) :
    execute mixProgram 6 s=some (field0 s) := by
  simp [execute,step,mixProgram,field0,hpc]

def field1 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 62 * r 2)
  let r:=Function.update r 9 (r 63 * r 3)
  let r:=Function.update r 8 (r 8 - r 9)
  let r:=Function.update r 4 (r 4 + r 8)
  {s with pc:=22,registers:=r}

theorem field1_execute (s : MachineState) (hpc : s.pc=18) :
    execute mixProgram 4 s=some (field1 s) := by
  simp [execute,step,mixProgram,field1,hpc]

def field2 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 62 * r 3)
  let r:=Function.update r 9 (r 63 * r 2)
  let r:=Function.update r 8 (r 8 + r 9)
  let r:=Function.update r 5 (r 5 + r 8)
  {s with pc:=26,registers:=r}

theorem field2_execute (s : MachineState) (hpc : s.pc=22) :
    execute mixProgram 4 s=some (field2 s) := by
  simp [execute,step,mixProgram,field2,hpc]

def field3 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 64 * r 0)
  let r:=Function.update r 9 (r 65 * r 1)
  let r:=Function.update r 6 (r 8 - r 9)
  let r:=Function.update r 8 (r 64 * r 1)
  let r:=Function.update r 9 (r 65 * r 0)
  let r:=Function.update r 7 (r 8 + r 9)
  {s with pc:=32,registers:=r}

theorem field3_execute (s : MachineState) (hpc : s.pc=26) :
    execute mixProgram 6 s=some (field3 s) := by
  simp [execute,step,mixProgram,field3,hpc]

def field4 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 66 * r 2)
  let r:=Function.update r 9 (r 67 * r 3)
  let r:=Function.update r 8 (r 8 - r 9)
  let r:=Function.update r 6 (r 6 + r 8)
  {s with pc:=36,registers:=r}

theorem field4_execute (s : MachineState) (hpc : s.pc=32) :
    execute mixProgram 4 s=some (field4 s) := by
  simp [execute,step,mixProgram,field4,hpc]

def field5 (s : MachineState) : MachineState :=
  let r:=s.registers
  let r:=Function.update r 8 (r 66 * r 3)
  let r:=Function.update r 9 (r 67 * r 2)
  let r:=Function.update r 8 (r 8 + r 9)
  let r:=Function.update r 7 (r 7 + r 8)
  {s with pc:=40,registers:=r}

theorem field5_execute (s : MachineState) (hpc : s.pc=36) :
    execute mixProgram 4 s=some (field5 s) := by
  simp [execute,step,mixProgram,field5,hpc]

end NLARootComplexPairMix
end
