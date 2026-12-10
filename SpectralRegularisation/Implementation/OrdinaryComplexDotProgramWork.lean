module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexDotProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree

def dotProgram : Program := [
  .literal 0 0 1, .literal 1 0 2,
  .indexLiteral 2 0 3, .indexLiteral 3 1 4, .indexLiteral 4 2 5,
  .indexMul 5 1 4 6, .indexAdd 6 15 2 7, .indexAdd 7 16 2 8,
  .indexBranchLT 2 0 9 26,
  .read 2 6 10, .indexAdd 8 6 3 11, .read 3 8 12,
  .read 4 7 13, .indexAdd 9 7 3 14, .read 5 9 15,
  .mul 6 2 4 16, .mul 7 3 5 17, .sub 6 6 7 18,
  .add 0 0 6 19, .mul 6 2 5 20, .mul 7 3 4 21,
  .add 6 6 7 22, .add 1 1 6 23,
  .indexAdd 6 6 4 24, .indexAdd 7 7 5 25, .indexAdd 2 2 3 8,
  .write 17 0 27, .indexAdd 10 17 3 28, .write 10 1 29, .halt]

def initialized (s : MachineState) : MachineState :=
  {s with
    pc := 8
    registers := Function.update (Function.update s.registers 0 0) 1 0
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 2 0) 3 1) 4 2)
      5 (s.indices 1*2)) 6 (s.indices 15)) 7 (s.indices 16)}

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 15
    indices := Function.update (Function.update s.indices 8 (s.indices 6+s.indices 3))
      9 (s.indices 7+s.indices 3)
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 2 (s.memory (s.indices 6))) 3 (s.memory (s.indices 6+s.indices 3)))
      4 (s.memory (s.indices 7))) 5 (s.memory (s.indices 7+s.indices 3))}

def arithmetic (s : MachineState) : MachineState :=
  let ar := s.registers 2
  let ai := s.registers 3
  let br := s.registers 4
  let bi := s.registers 5
  {s with
    pc := 23
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 0 (s.registers 0+(ar*br-ai*bi)))
      1 (s.registers 1+(ar*bi+ai*br))) 6 (ar*bi+ai*br)) 7 (ai*br)}

def advanced (s : MachineState) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update (Function.update s.indices
      6 (s.indices 6+s.indices 4)) 7 (s.indices 7+s.indices 5))
      2 (s.indices 2+s.indices 3)}

def bodyResult (s : MachineState) : MachineState := advanced (arithmetic (loaded s))

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 29
    indices := Function.update s.indices 10 (s.indices 17+s.indices 3)
    memory := Function.update (Function.update s.memory (s.indices 17) (s.registers 0))
      (s.indices 17+s.indices 3) (s.registers 1)}

theorem length : dotProgram.length=30 := rfl
theorem halt_fetch : dotProgram[29]?=some .halt := rfl

theorem initialize_execute (s : MachineState) (hp : s.pc=0) :
    execute dotProgram 8 s=some (initialized s) := by
  simp [execute,step,dotProgram,initialized,hp]

theorem load_execute (s : MachineState) (hp : s.pc=9) :
    execute dotProgram 6 s=some (loaded s) := by
  simp [execute,step,dotProgram,loaded,hp]

theorem arithmetic_execute (s : MachineState) (hp : s.pc=15) :
    execute dotProgram 8 s=some (arithmetic s) := by
  simp [execute,step,dotProgram,arithmetic,hp]
  funext r
  by_cases h0 : r=0 <;> by_cases h1 : r=1 <;>
    by_cases h6 : r=6 <;> by_cases h7 : r=7 <;> simp_all

theorem advance_execute (s : MachineState) (hp : s.pc=23) :
    execute dotProgram 3 s=some (advanced s) := by
  simp [execute,step,dotProgram,advanced,hp]

theorem body_execute (s : MachineState) (hp : s.pc=8)
    (hlt : s.indices 2<s.indices 0) :
    execute dotProgram 18 s=some (bodyResult s) := by
  have hfirst : execute dotProgram 1 s=some {s with pc:=9} := by
    simp [execute,step,dotProgram,hp,hlt]
  rw [show 18=1+(6+(8+3)) by decide,execute_add,hfirst,Option.bind_some,
    execute_add,load_execute _ rfl,Option.bind_some,
    execute_add,arithmetic_execute _ rfl,Option.bind_some]
  exact advance_execute _ rfl

theorem finish_execute (s : MachineState) (hp : s.pc=8)
    (hge : s.indices 0≤s.indices 2) :
    execute dotProgram 4 s=some (stored s) := by
  simp [execute,step,dotProgram,stored,hp,Nat.not_lt.mpr hge]

end NLAOrdinaryComplexDotProgram
