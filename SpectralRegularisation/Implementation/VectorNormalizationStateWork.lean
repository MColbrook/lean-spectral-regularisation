module

public import SpectralRegularisation.Implementation.VectorNormalizationProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationState
open DeterministicSpectralRegularisation NLAVectorNormalizationProgram

def gatherState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 59690 0) 0 (s.indices 59000))
      16 (s.indices 59001)) 17 (s.indices 59600)) 20 (s.indices 59002)}

def firstScaleState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 15 (s.indices 59600))
      16 (s.indices 59000)
    registers := Function.update (Function.update s.registers 8 (s.registers 70)) 9 0}

def sumState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 59001 (s.indices 59600)) 59002 1}

def normState (s : MachineState) : MachineState :=
  {s with pc := 1, registers := Function.update s.registers 0 (s.registers 64)}

def finalScaleState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update s.indices 15 (s.indices 59600))
      16 (s.indices 59000)
    registers := Function.update (Function.update (Function.update s.registers 78
      (s.registers 1)) 8 (s.registers 1)) 9 0}

theorem gatherSetup_execution (s : MachineState) :
    execute gatherSetup 5 {s with pc:=0} = some (gatherState s) ∧
    Halted gatherSetup (gatherState s) := by
  constructor <;> simp [execute,step,gatherSetup,gatherState,Halted]

theorem firstScaleSetup_execution (s : MachineState) (hz : s.indices 59690 = 0) :
    execute firstScaleSetup 4 {s with pc:=0} = some (firstScaleState s) ∧
    Halted firstScaleSetup (firstScaleState s) := by
  constructor <;> simp [execute,step,firstScaleSetup,firstScaleState,Halted,hz]

theorem sumSetup_execution (s : MachineState) (hz : s.indices 59690 = 0) :
    execute sumSetup 2 {s with pc:=0} = some (sumState s) ∧
    Halted sumSetup (sumState s) := by
  constructor <;> simp [execute,step,sumSetup,sumState,Halted,hz]

theorem normSetup_execution (s : MachineState) :
    execute normSetup 1 {s with pc:=0} = some (normState s) ∧
    Halted normSetup (normState s) := by
  constructor <;> simp [execute,step,normSetup,normState,Halted]

theorem finalScaleSetup_execution (s : MachineState) (hz : s.indices 59690 = 0) :
    execute finalScaleSetup 5 {s with pc:=0} = some (finalScaleState s) ∧
    Halted finalScaleSetup (finalScaleState s) := by
  constructor <;> simp [execute,step,finalScaleSetup,finalScaleState,Halted,hz]

theorem callResult_pc (b next : ℕ) (s : MachineState) :
    (callResult b next s).pc = address next := rfl

theorem callResult_indices (b next : ℕ) (s : MachineState) :
    (callResult b next s).indices = s.indices := rfl

theorem callResult_registers (b next : ℕ) (s : MachineState) :
    (callResult b next s).registers = s.registers := rfl

theorem callResult_memory (b next : ℕ) (s : MachineState) :
    (callResult b next s).memory = s.memory := rfl

end NLAVectorNormalizationState
end
