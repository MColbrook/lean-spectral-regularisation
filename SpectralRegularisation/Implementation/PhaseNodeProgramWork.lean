module

public import SpectralRegularisation.Implementation.PhaseNodeTargetWork
public import SpectralRegularisation.Implementation.PhaseNearestIntegerCallerWork

@[expose] public section

/-! One ordinary scalar-node test. The nearest-index loop is the frozen fixed
program; all branch, target and squared-norm work is charged explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeProgram
open DeterministicSpectralRegularisation NLAPhaseNodeTarget NLAPhaseNearestInteger

def front : Program := [
  .mul 23 27 27 1,.mul 25 28 28 2,.add 23 23 25 3,
  .mul 24 29 29 4,.mul 25 30 30 5,.add 24 24 25 6,
  .literal 26 4 7,.mul 25 26 24 8,.branchLT 23 25 9 77]

def tailCode : Program := [
  .indexToReal 4 1 60,.div 4 4 31 61,.literal 5 1 62,.add 4 5 4 63,
  .mul 5 29 4 64,.sub 5 27 5 65,.mul 6 30 4 66,.sub 6 28 6 67,
  .mul 5 5 5 68,.mul 6 6 6 69,.add 25 5 6 70,.literal 6 100 71,
  .mul 26 31 31 72,.mul 26 6 26 73,.div 26 23 26 74,
  .branchLT 25 26 75 76,.indexLiteral 37001 1 79,.indexLiteral 37001 0 79,
  .indexLiteral 1 0 78,.indexLiteral 37001 0 79,.halt]

def targetReturn : Instruction := .copy 0 0 23
def nearestReturn : Instruction := .copy 0 0 59
def mappedNearest : Program := nearestProgram.map (relocateInstruction 23 nearestReturn)
def beforeNearest : Program := front++targetProgram.map (relocateInstruction 9 targetReturn)
def nodeProgram : Program := embedProgram front targetProgram (mappedNearest++tailCode) targetReturn

theorem front_length : front.length=9 := by decide
theorem beforeNearest_length : beforeNearest.length=23 := by decide
theorem nodeProgram_length : nodeProgram.length=80 := by decide

theorem as_nearest_embed : nodeProgram=embedProgram beforeNearest nearestProgram tailCode nearestReturn := by
  simp [nodeProgram,beforeNearest,embedProgram,mappedNearest,front_length,List.append_assoc,
    List.length_append,List.length_map,targetProgram_length]

theorem nodeProgram_halted (s : MachineState) (hpc : s.pc=79) : Halted nodeProgram s := by
  simp [Halted,nodeProgram,embedProgram,front,mappedNearest,tailCode,targetProgram,hpc,nearestProgram_length]

def frontState (pc : ℕ) (s : MachineState) (a b : ℂ) : MachineState :=
  let r0:=Function.update s.registers 23 (a.re*a.re)
  let r1:=Function.update r0 25 (a.im*a.im)
  let r2:=Function.update r1 23 (squaredModulus a)
  let r3:=Function.update r2 24 (b.re*b.re)
  let r4:=Function.update r3 25 (b.im*b.im)
  let r5:=Function.update r4 24 (squaredModulus b)
  let r6:=Function.update r5 26 4
  {s with pc:=pc,registers:=Function.update r6 25 (4*squaredModulus b)}

theorem front_execute (a b : ℂ) (s : MachineState)
    (hpc : s.pc=0) (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im) :
    execute nodeProgram 9 s=some (frontState
      (if squaredModulus a<4*squaredModulus b then 9 else 77) s a b) := by
  by_cases h : a.re*a.re+a.im*a.im<4*(b.re*b.re+b.im*b.im)
  · simp [execute,step,nodeProgram,embedProgram,front,hpc,haR,haI,hbR,hbI,frontState,squaredModulus,h]
  · simp [execute,step,nodeProgram,embedProgram,front,hpc,haR,haI,hbR,hbI,frontState,squaredModulus,h]

end NLAPhaseNodeProgram
