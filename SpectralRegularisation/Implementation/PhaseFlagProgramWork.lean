module

public import SpectralRegularisation.Implementation.PhaseFlagInitializationWork
public import SpectralRegularisation.Implementation.PhaseFlagRowCallerWork
public import SpectralRegularisation.Implementation.PhaseFlagScanCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagProgram
open DeterministicSpectralRegularisation NLAPhaseFlagInitialization
open NLAPhaseFlagRowProgram NLAPhaseFlagScan

def loopPrefix : Program := [.indexLiteral 37022 0 1,.indexLiteral 37026 1 2]
def initReturn : Instruction := .copy 0 0 15
def bump : Instruction := .indexAdd 37022 37022 37026 15
def guard : Instruction := .indexBranchLT 37022 37023 16 114
def beforeRow : Program := loopPrefix++initProgram.map (relocateInstruction 2 initReturn)++[guard]
def mappedScan : Program := scanProgram.map (relocateInstruction 114 .halt)
def phaseProgram : Program := embedProgram beforeRow rowProgram mappedScan bump
def beforeScan : Program := beforeRow++rowProgram.map (relocateInstruction 16 bump)
def afterInit : Program := [guard]++rowProgram.map (relocateInstruction 16 bump)++mappedScan

theorem prefix_length : loopPrefix.length=2 := by decide
theorem beforeRow_length : beforeRow.length=16 := by simp [beforeRow,prefix_length,initProgram_length]
theorem beforeScan_length : beforeScan.length=114 := by simp [beforeScan,beforeRow_length,rowProgram_length]
theorem phaseProgram_length : phaseProgram.length=123 := by simp [phaseProgram,embedProgram,beforeRow_length,rowProgram_length,mappedScan,scanProgram_length]
theorem as_init_embed : phaseProgram=embedProgram loopPrefix initProgram afterInit initReturn := by
  simp [phaseProgram,embedProgram,beforeRow,prefix_length,initProgram_length,afterInit,List.append_assoc]
theorem as_scan_embed : phaseProgram=embedProgram beforeScan scanProgram [] .halt := by
  simp [phaseProgram,embedProgram,beforeScan,beforeRow_length,rowProgram_length,mappedScan,List.append_assoc]
theorem guard_fetched : phaseProgram[15]?=some guard := by rfl

def startState (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 37022 0) 37026 1}

theorem prefix_execute (s : MachineState) (hp : s.pc=0) :
    execute phaseProgram 2 s=some (startState s) := by
  simp [execute,step,phaseProgram,embedProgram,beforeRow,loopPrefix,startState,hp]

end NLAPhaseFlagProgram
