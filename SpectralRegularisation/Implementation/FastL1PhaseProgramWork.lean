module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateRootWork
public import SpectralRegularisation.Implementation.FastL1RecordMergeSortRootWork
public import SpectralRegularisation.Implementation.FastL1PhysicalComponentCallerWork

@[expose] public section

/-! Fixed509-instruction reflection phase. Both record layouts, both
sorts, the actual empty tree and the full two-counter sweep are ordinary
code. Boolean signs are compile-time choices among four fixed phases. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def genArgs : List Assignment := [
  .add 114800 114379 114914,.add 114801 114001 114914,.add 114802 114851 114914]
def sortArgs : List Assignment := [
  .add 114310 114379 114914,.add 114311 114851 114914,.add 114312 114852 114914]
def ctorArgs : List Assignment := [
  .add 114480 114379 114914,.add 114481 114381 114914,
  .add 114482 114352 114914,.add 114483 114853 114914]
def sweepArgs : List Assignment := [
  .add 114700 114379 114914,.add 114701 114352 114914,.add 114702 114300 114914,
  .add 114500 114853 114914,.sub 114501 114381 114915,
  .add 114600 114853 114914,.add 114601 114501 114914]

def phaseHeader (a b : Bool) : Program := [
  .literal 20 (if a then -1 else 1) 1,.literal 21 (if b then -1 else 1) 2]++code genArgs 2
def genYCode : Program:=NLAFastL1RecordGenerateMachine.generateProgram false |>.map
  (relocateInstruction 5 (.copy 0 0 33))
def sortYCode : Program:=NLAFastL1RecordMergeSortProgram.sortProgram.map
  (relocateInstruction 36 (.copy 0 0 115))
def ctorCode : Program:=NLAFastL1TreeConstructorProgram.constructorProgram.map
  (relocateInstruction 119 (.copy 0 0 210))
def genXCode : Program:=NLAFastL1RecordGenerateMachine.generateProgram true |>.map
  (relocateInstruction 213 (.copy 0 0 241))
def sortXCode : Program:=NLAFastL1RecordMergeSortProgram.sortProgram.map
  (relocateInstruction 244 (.copy 0 0 323))
def sweepCode : Program:=NLAFastL1SweepProgram.sweepProgram.map
  (relocateInstruction 330 (.copy 0 0 508))

def beforeSortY (a b : Bool) : Program:=phaseHeader a b++genYCode++code sortArgs 33
def beforeCtor (a b : Bool) : Program:=beforeSortY a b++sortYCode++code ctorArgs 115
def beforeGenX (a b : Bool) : Program:=beforeCtor a b++ctorCode++code genArgs 210
def beforeSortX (a b : Bool) : Program:=beforeGenX a b++genXCode++code sortArgs 241
def beforeSweep (a b : Bool) : Program:=beforeSortX a b++sortXCode++code sweepArgs 323
def phaseProgram (a b : Bool) : Program:=beforeSweep a b++sweepCode++[.halt]

theorem header_length (a b : Bool) : (phaseHeader a b).length=5:=by simp [phaseHeader,genArgs,code_length]
theorem genY_length : genYCode.length=28:=by simp [genYCode,NLAFastL1RecordGenerateMachine.program_length]
theorem sortY_length : sortYCode.length=79:=by simp [sortYCode,NLAFastL1RecordMergeSortProgram.sortProgram_length]
theorem ctor_length : ctorCode.length=91:=by simp [ctorCode,NLAFastL1TreeConstructorProgram.program_length]
theorem genX_length : genXCode.length=28:=by simp [genXCode,NLAFastL1RecordGenerateMachine.program_length]
theorem sortX_length : sortXCode.length=79:=by simp [sortXCode,NLAFastL1RecordMergeSortProgram.sortProgram_length]
theorem sweep_length : sweepCode.length=178:=by simp [sweepCode,NLAFastL1SweepProgram.program_length]
theorem beforeSortY_length (a b : Bool) : (beforeSortY a b).length=36:=by simp [beforeSortY,header_length,genY_length,code_length,sortArgs]
theorem beforeCtor_length (a b : Bool) : (beforeCtor a b).length=119:=by simp [beforeCtor,beforeSortY_length,sortY_length,code_length,ctorArgs]
theorem beforeGenX_length (a b : Bool) : (beforeGenX a b).length=213:=by simp [beforeGenX,beforeCtor_length,ctor_length,code_length,genArgs]
theorem beforeSortX_length (a b : Bool) : (beforeSortX a b).length=244:=by simp [beforeSortX,beforeGenX_length,genX_length,code_length,sortArgs]
theorem beforeSweep_length (a b : Bool) : (beforeSweep a b).length=330:=by simp [beforeSweep,beforeSortX_length,sortX_length,code_length,sweepArgs]
theorem program_length (a b : Bool) : (phaseProgram a b).length=509:=by simp [phaseProgram,beforeSweep_length,sweep_length]

def afterGenY : Program:=code sortArgs 33++sortYCode++code ctorArgs 115++ctorCode++code genArgs 210++genXCode++
  code sortArgs 241++sortXCode++code sweepArgs 323++sweepCode++[.halt]
def afterSortY : Program:=code ctorArgs 115++ctorCode++code genArgs 210++genXCode++code sortArgs 241++
  sortXCode++code sweepArgs 323++sweepCode++[.halt]
def afterCtor : Program:=code genArgs 210++genXCode++code sortArgs 241++sortXCode++code sweepArgs 323++sweepCode++[.halt]
def afterGenX : Program:=code sortArgs 241++sortXCode++code sweepArgs 323++sweepCode++[.halt]
def afterSortX : Program:=code sweepArgs 323++sweepCode++[.halt]

theorem genY_embed (a b : Bool) : phaseProgram a b=embedProgram (phaseHeader a b)
    (NLAFastL1RecordGenerateMachine.generateProgram false) afterGenY (.copy 0 0 33) := by
  simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,beforeSortY,genYCode,afterGenY,embedProgram,header_length,List.append_assoc]
theorem sortY_embed (a b : Bool) : phaseProgram a b=embedProgram (beforeSortY a b)
    NLAFastL1RecordMergeSortProgram.sortProgram afterSortY (.copy 0 0 115) := by
  simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,sortYCode,afterSortY,embedProgram,beforeSortY_length,List.append_assoc]
theorem ctor_embed (a b : Bool) : phaseProgram a b=embedProgram (beforeCtor a b)
    NLAFastL1TreeConstructorProgram.constructorProgram afterCtor (.copy 0 0 210) := by
  simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,ctorCode,afterCtor,embedProgram,beforeCtor_length,List.append_assoc]
theorem genX_embed (a b : Bool) : phaseProgram a b=embedProgram (beforeGenX a b)
    (NLAFastL1RecordGenerateMachine.generateProgram true) afterGenX (.copy 0 0 241) := by
  simp [phaseProgram,beforeSweep,beforeSortX,genXCode,afterGenX,embedProgram,beforeGenX_length,List.append_assoc]
theorem sortX_embed (a b : Bool) : phaseProgram a b=embedProgram (beforeSortX a b)
    NLAFastL1RecordMergeSortProgram.sortProgram afterSortX (.copy 0 0 323) := by
  simp [phaseProgram,beforeSweep,sortXCode,afterSortX,embedProgram,beforeSortX_length,List.append_assoc]
theorem sweep_embed (a b : Bool) : phaseProgram a b=embedProgram (beforeSweep a b)
    NLAFastL1SweepProgram.sweepProgram [.halt] (.copy 0 0 508) := by
  simp [phaseProgram,sweepCode,embedProgram,beforeSweep_length]

theorem return_execute (a b : Bool) (next : ℕ) (s : MachineState)
    (hFetch : (phaseProgram a b)[s.pc]?=some (.copy 0 0 next)) :
    execute (phaseProgram a b) 1 s=some {s with pc:=next}:=by simp [execute,step,hFetch]

theorem halted (a b : Bool) (s : MachineState) (hp : s.pc=508) : Halted (phaseProgram a b) s:=by
  unfold Halted
  have hL : (beforeSweep a b++sweepCode).length=508:=by simp [beforeSweep_length,sweep_length]
  rw [phaseProgram,hp,←hL]
  simpa only [List.append_nil] using instruction_at_prefix (beforeSweep a b++sweepCode) [] .halt

end NLAFastL1PhaseProgram
end
