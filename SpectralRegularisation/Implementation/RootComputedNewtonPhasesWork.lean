module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtPhasesWork

@[expose] public section

/-! The Newton count is computed by the existing eight-instruction ceil-log
kernel. Only raw bits at Nat84003 and the original real data are supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

def countBefore : Program := [
  .indexLiteral 84004 1 1,.indexAdd 105 84003 84004 2]

def countAfter : Program :=
  [.indexLiteral 84005 2 11,.indexAdd 84000 100 84005 12] ++
    newtonProgram.map (relocateInstruction 12 .halt)

def computedNewtonProgram : Program :=
  embedProgram countBefore NLANaturalCeilLog.ceilLogProgram countAfter (.copy 0 0 10)

def newtonBefore : Program :=
  countBefore ++ NLANaturalCeilLog.ceilLogProgram.map
    (relocateInstruction 2 (.copy 0 0 10)) ++
    [.indexLiteral 84005 2 11,.indexAdd 84000 100 84005 12]

def countReady (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 84004 1) 105 (s.indices 84003+1)}

def countChosen (s : MachineState) : MachineState :=
  {s with
    pc := 12
    indices := Function.update (Function.update s.indices 84005 2) 84000 (s.indices 100+2)}

theorem computedNewtonProgram_length : computedNewtonProgram.length=25 := rfl

theorem newtonBefore_length : newtonBefore.length=12 := rfl

theorem computedNewtonProgram_as_newton :
    computedNewtonProgram=embedProgram newtonBefore newtonProgram [] .halt := by
  rfl

theorem count_setup (s : MachineState) (hp : s.pc=0) :
    execute computedNewtonProgram 2 s=some (countReady s) := by
  simp [execute,step,computedNewtonProgram,embedProgram,countBefore,hp,countReady]

theorem count_return (s : MachineState) (hp : s.pc=9) :
    execute computedNewtonProgram 1 s=some {s with pc:=10} := by
  simp [execute,step,computedNewtonProgram,embedProgram,countBefore,
    NLANaturalCeilLog.ceilLogProgram,hp,countAfter,relocateInstruction]

theorem count_choose (s : MachineState) (hp : s.pc=10) :
    execute computedNewtonProgram 2 s=some (countChosen s) := by
  simp [execute,step,computedNewtonProgram,embedProgram,countBefore,
    NLANaturalCeilLog.ceilLogProgram,hp,countAfter,countChosen]

end NLARootReciprocalSqrt
end
