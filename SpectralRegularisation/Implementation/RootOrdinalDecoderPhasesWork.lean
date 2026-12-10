module

public import SpectralRegularisation

@[expose] public section

/-! Unary decoding of an exact natural ordinal stored in a real word.
Uses only the existing17 instructions: no real-to-index conversion opcode.
The real input is compared with actual natural-counter casts; the full cost
of that loop is included. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOrdinalDecoder
open DeterministicSpectralRegularisation

def ordinalProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexToReal 1 1 3,
  .branchLT 1 0 4 5,
  .indexAdd 1 1 2 2,
  .halt]

def ready (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update (Function.update s.indices 1 0) 2 1}

def readCounter (s : MachineState) : MachineState :=
  {s with pc:=3,registers:=Function.update s.registers 1 (s.indices 1:ℝ)}

def advanced (s : MachineState) : MachineState :=
  {readCounter s with pc:=2,indices:=Function.update s.indices 1 (s.indices 1+s.indices 2)}

theorem ordinalProgram_length : ordinalProgram.length=6 := rfl

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute ordinalProgram 2 s=some (ready s) := by
  simp [execute,step,ordinalProgram,ready,hp]

theorem body_execute (s : MachineState) (hp : s.pc=2)
    (hlt : (s.indices 1:ℝ) < s.registers 0) :
    execute ordinalProgram 3 s=some (advanced s) := by
  simp [execute,step,ordinalProgram,advanced,readCounter,hp,hlt]

theorem finish_execute (s : MachineState) (hp : s.pc=2)
    (hge : s.registers 0 ≤ (s.indices 1:ℝ)) :
    execute ordinalProgram 2 s=some {readCounter s with pc:=5} ∧
      Halted ordinalProgram {readCounter s with pc:=5} := by
  constructor
  · simp [execute,step,ordinalProgram,readCounter,hp,not_lt.mpr hge]
  · rfl

end NLARootOrdinalDecoder
end
