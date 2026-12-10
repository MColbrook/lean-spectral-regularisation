module

public import SpectralRegularisation

@[expose] public section

/-! Literal natural-index loops for the FFT controller. Division and powers
in contracts describe ordinary counted loops, not additional RAM opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFFTIndexPrimitives
open DeterministicSpectralRegularisation

def halvingProgram : Program := [
  .indexLiteral 62201 0 1,
  .indexAdd 62202 62200 62201 2,
  .indexLiteral 62203 2 3,
  .indexLiteral 62204 1 4,
  .indexLiteral 62205 0 5,
  .indexBranchLT 62202 62203 8 6,
  .indexSub 62202 62202 62203 7,
  .indexAdd 62201 62201 62204 5,
  .halt]

def halfInitialized (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 62201 0) 62202 (s.indices 62200))
      62203 2) 62204 1) 62205 0}

def halfBody (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update (Function.update s.indices
      62202 (s.indices 62202-s.indices 62203))
      62201 (s.indices 62201+s.indices 62204)}

def powerProgram : Program := [
  .indexLiteral 62301 1 1,
  .indexLiteral 62302 0 2,
  .indexLiteral 62303 2 3,
  .indexLiteral 62304 1 4,
  .indexBranchLT 62302 62300 5 7,
  .indexMul 62301 62301 62303 6,
  .indexAdd 62302 62302 62304 4,
  .halt]

def powerInitialized (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update (Function.update
      s.indices 62301 1) 62302 0) 62303 2) 62304 1}

def powerBody (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update s.indices
      62301 (s.indices 62301*s.indices 62303))
      62302 (s.indices 62302+s.indices 62304)}

theorem half_initialize_execute (s : MachineState) (hp : s.pc=0) :
    execute halvingProgram 5 s=some (halfInitialized s) := by
  simp [execute,step,halvingProgram,halfInitialized,hp]

theorem half_body_execute (s : MachineState) (hp : s.pc=5)
    (hge : s.indices 62203 ≤ s.indices 62202) :
    execute halvingProgram 3 s=some (halfBody s) := by
  simp [execute,step,halvingProgram,halfBody,hp,Nat.not_lt.mpr hge]

theorem half_finish_execute (s : MachineState) (hp : s.pc=5)
    (hlt : s.indices 62202 < s.indices 62203) :
    execute halvingProgram 1 s=some {s with pc:=8} := by
  simp [execute,step,halvingProgram,hp,hlt]

theorem power_initialize_execute (s : MachineState) (hp : s.pc=0) :
    execute powerProgram 4 s=some (powerInitialized s) := by
  simp [execute,step,powerProgram,powerInitialized,hp]

theorem power_body_execute (s : MachineState) (hp : s.pc=4)
    (hlt : s.indices 62302 < s.indices 62300) :
    execute powerProgram 3 s=some (powerBody s) := by
  simp [execute,step,powerProgram,powerBody,hp,hlt]

theorem power_finish_execute (s : MachineState) (hp : s.pc=4)
    (hge : s.indices 62300 ≤ s.indices 62302) :
    execute powerProgram 1 s=some {s with pc:=7} := by
  simp [execute,step,powerProgram,hp,Nat.not_lt.mpr hge]

end NLARootFFTIndexPrimitives
end
