module

public import SpectralRegularisation.Implementation.RootCircleNormalizationMathWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.TaylorTranslationExecutionWork
public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! One fixed forward circle-preparation program per static Toom radix.
Ordinary inputs:32000=m,32002=original polynomial source,32003=fresh arena,
real6100/6101=centre,6102=positive radius. The original polynomial is copied,
Taylor-translated in the copy, and geometrically scaled by r^(j-m).
The inverse radius and binary integer power are actually executed.
Outputs32002=normalized S source,32003=fresh recovery arena;32009/32010
retain factor degree/coefficient bits. Whole ordinary execution is separate.
Attribution: checked PadCopy, TaylorTranslation, ScalarIntegerPower,
geometric scaling and the finite sequence compiler are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCirclePreparationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def workspaceEnd (radix m arena : ℕ) : ℕ := arena+(10+67*radix)*(m+1)

def copyAssignments (radix : ℕ) : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,.literal 32021 (10+67*radix),
  .add 32018 32002 32013,.add 32020 32000 32014,
  .mul 32019 32020 32021,.add 32019 32003 32019,
  .add 0 32020 32013,.add 1 32020 32013,
  .add 16 32018 32013,.add 17 32003 32013]

def taylorAssignments : List Assignment := [
  .add 0 32020 32013,.add 15 32003 32013,
  .mul 32022 32020 32015,.add 17 32003 32022]

def centreProgram : Program := [.copy 0 6100 1,.copy 1 6101 2,.halt]

def centreResult (s : MachineState) : MachineState :=
  {s with
    pc:=2,
    registers:=Function.update (Function.update s.registers 0 (s.registers 6100)) 1 (s.registers 6101)}

def powerInputProgram : Program := [
  .literal 0 1 1,.div 5 0 6102 2,.copy 6103 5 3,.indexToReal 0 32000 4,.halt]

def powerInputResult (s : MachineState) : MachineState :=
  {s with
    pc:=4,
    registers:=Function.update (Function.update (Function.update s.registers 5 (s.registers 6102)⁻¹) 6103 (s.registers 6102)⁻¹) 0 (s.indices 32000:ℝ)}

def scaleAssignments : List Assignment := [.add 0 32020 32013,.add 15 32003 32013]

def scaleInputProgram : Program := [.copy 6104 4 1,.copy 8 4 2,.copy 9 6102 3,.halt]

def scaleInputResult (s : MachineState) : MachineState :=
  {s with
    pc:=3,
    registers:=Function.update (Function.update (Function.update s.registers 6104 (s.registers 4)) 8 (s.registers 4)) 9 (s.registers 6102)}

def finishAssignments : List Assignment := [
  .add 32002 32003 32013,.add 32003 32019 32013,
  .add 0 32000 32013,.add 16 32002 32013,.add 17 32003 32013]

def preparationSources (radix : ℕ) : List Program := [
  program (copyAssignments radix),NLAPolynomialPadCopy.padCopyProgram,
  program taylorAssignments,centreProgram,NLATaylorTranslationProgram.translationProgram radix,
  powerInputProgram,NLAScalarIntegerPower.powerProgram,program scaleAssignments,
  scaleInputProgram,NLAGeometricCoefficientScaleMachine.scaleProgram,program finishAssignments]

def preparationSize (radix : ℕ) : ℕ := NLATaylorTranslationProgram.address radix 7+120

def preparationProgram (radix : ℕ) : Program :=
  chainCode (preparationSources radix) 0 (preparationSize radix)++[.halt]

theorem workspaceEnd_eq (radix m arena : ℕ) :
    NLATaylorTranslationSetup.workspaceEnd radix (m+1) (arena+2*(m+1))=workspaceEnd radix m arena := by
  rw [NLATaylorTranslationSetup.workspaceEnd_formula]
  unfold workspaceEnd
  ring

theorem assignment_lengths (radix : ℕ) :
    (copyAssignments radix).length=12 ∧ taylorAssignments.length=4 ∧
      scaleAssignments.length=2 ∧ finishAssignments.length=5 := by
  simp [copyAssignments,taylorAssignments,scaleAssignments,finishAssignments]

theorem source_size (radix : ℕ) :
    ((preparationSources radix).map List.length).sum=preparationSize radix := by
  simp [preparationSources,program_length,copyAssignments,taylorAssignments,scaleAssignments,
    finishAssignments,centreProgram,powerInputProgram,scaleInputProgram,
    NLAPolynomialPadCopy.padCopyProgram_length,NLATaylorTranslationProgram.translationProgram_length,
    NLAScalarIntegerPower.powerProgram_length,NLAGeometricCoefficientScaleMachine.scaleProgram_length,
    preparationSize]
  omega

theorem preparation_length (radix : ℕ) :
    (preparationProgram radix).length=(NLATaylorTranslationProgram.translationProgram radix).length+120 := by
  rw [preparationProgram,List.length_append,chainCode_length,source_size,
    NLATaylorTranslationProgram.translationProgram_length]
  simp [preparationSize]

theorem preparation_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=preparationSize radix) :
    Halted (preparationProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (preparationSources radix) 0 (preparationSize radix)) [] .halt
  rw [chainCode_length,source_size] at h
  simpa only [Halted,preparationProgram,hpc] using h

theorem preparation_trace_executes (radix : ℕ) (initial output : MachineState) (ticks : ℕ)
    (h : ChainExecution (preparationSources radix) initial ticks output) :
    execute (preparationProgram radix) ticks {initial with pc:=0}=some {output with pc:=preparationSize radix} := by
  have he:=chainExecution_compile h [] [.halt] (preparationSize radix)
  simpa [preparationProgram,preparationSources] using he

theorem centre_execute (s : MachineState) (hpc : s.pc=0) :
    execute centreProgram 2 s=some (centreResult s) ∧ Halted centreProgram (centreResult s) := by
  constructor <;> simp [execute,step,Halted,centreProgram,centreResult,hpc]

theorem powerInput_execute (s : MachineState) (hpc : s.pc=0) (hr : s.registers 6102≠0) :
    execute powerInputProgram 4 s=some (powerInputResult s) ∧ Halted powerInputProgram (powerInputResult s) := by
  constructor
  · simp [execute,step,powerInputProgram,powerInputResult,hpc,hr,one_div]
    funext i
    by_cases h0 : i=0 <;> simp_all [Function.update_apply]
  · simp [Halted,powerInputProgram,powerInputResult]

theorem scaleInput_execute (s : MachineState) (hpc : s.pc=0) :
    execute scaleInputProgram 3 s=some (scaleInputResult s) ∧ Halted scaleInputProgram (scaleInputResult s) := by
  constructor <;> simp [execute,step,Halted,scaleInputProgram,scaleInputResult,hpc]

end NLARootCirclePreparationProgram
end
