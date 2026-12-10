module

public import SpectralRegularisation.Implementation.ComplexScalarProductWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency
public import SpectralRegularisation.Implementation.RectangularTileGeometryWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductProgram
open DeterministicSpectralRegularisation

/-! Actual diagonal(A*B) without materializing the full product. The input
matrices are ordinary interleaved n by n arrays. Each row/column dot product
uses only four real loads, six field arithmetic steps and two accumulator
adds per term. No matrix-product, inner-product or diagonal opcode is used. -/

def diagonalProgram : Program := [
  .indexLiteral 2011 1 1,.indexLiteral 2013 2 2,.indexMul 2012 2000 2013 3,
  .indexLiteral 2014 0 4,.indexAdd 2018 2003 2014 5,
  .indexBranchLT 2014 2000 6 37,
  .indexMul 2016 2014 2000 7,.indexMul 2016 2016 2013 8,
  .indexAdd 2016 2001 2016 9,
  .indexMul 2017 2014 2013 10,.indexAdd 2017 2002 2017 11,
  .literal 8 0 12,.literal 9 0 13,.indexLiteral 2015 0 14,
  .indexBranchLT 2015 2000 15 32,
  .read 0 2016 16,.indexAdd 2016 2016 2011 17,
  .read 1 2016 18,.indexAdd 2016 2016 2011 19,
  .read 2 2017 20,.indexAdd 2019 2017 2011 21,.read 3 2019 22,
  .mul 4 0 2 23,.mul 5 1 3 24,.sub 4 4 5 25,
  .mul 6 0 3 26,.mul 7 1 2 27,.add 6 6 7 28,
  .add 8 8 4 29,.add 9 9 6 30,.indexAdd 2017 2017 2012 31,
  .indexAdd 2015 2015 2011 14,
  .write 2018 8 33,.indexAdd 2018 2018 2011 34,
  .write 2018 9 35,.indexAdd 2018 2018 2011 36,
  .indexAdd 2014 2014 2011 5,.halt]

theorem diagonalProgram_length : diagonalProgram.length = 38 := rfl

def loaded (s : MachineState) : MachineState := {s with
  pc := 22
  indices := Function.update (Function.update s.indices 2016 (s.indices 2016+2)) 2019 (s.indices 2017+1)
  registers := Function.update (Function.update (Function.update (Function.update s.registers
    0 (s.memory (s.indices 2016))) 1 (s.memory (s.indices 2016+1)))
      2 (s.memory (s.indices 2017))) 3 (s.memory (s.indices 2017+1))}

/-- Reuse of the already checked scalar-product field schedule; its program
counter is adapted to this caller's actual six-instruction slice. -/
def fields (s : MachineState) : MachineState := {NLAComplexScalarProduct.fields s with pc := 28}

def accumulated (s : MachineState) : MachineState := {s with
  pc := 31
  indices := Function.update s.indices 2017 (s.indices 2017+s.indices 2012)
  registers := Function.update (Function.update s.registers 8 (s.registers 8+s.registers 4))
    9 (s.registers 9+s.registers 6)}

def termResult (s : MachineState) : MachineState := accumulated (fields (loaded s))

theorem loaded_execute (s : MachineState) (hp : s.pc = 15) (hOne : s.indices 2011 = 1) :
    execute diagonalProgram 7 s = some (loaded s) := by
  simp [execute,step,diagonalProgram,hp,hOne,loaded,Nat.add_assoc]

theorem fields_execute (s : MachineState) (hp : s.pc = 22) :
    execute diagonalProgram 6 s = some (fields s) := by
  simp [execute,step,diagonalProgram,hp,fields,NLAComplexScalarProduct.fields]

theorem accumulated_execute (s : MachineState) (hp : s.pc = 28) :
    execute diagonalProgram 3 s = some (accumulated s) := by
  simp [execute,step,diagonalProgram,hp,accumulated]

theorem term_execute (s : MachineState) (hp : s.pc = 15) (hOne : s.indices 2011 = 1) :
    execute diagonalProgram 16 s = some (termResult s) := by
  rw [show 16 = 7+(6+3) by decide,execute_add,loaded_execute s hp hOne,Option.bind_some,
    execute_add,fields_execute _ rfl,Option.bind_some,accumulated_execute _ rfl]
  rfl

theorem term_memory (s : MachineState) : (termResult s).memory = s.memory := rfl

theorem term_accumulator (s : MachineState) :
    Complex.mk ((termResult s).registers 8) ((termResult s).registers 9) =
      Complex.mk (s.registers 8) (s.registers 9)+
        NLAComplexScalarProduct.complexWord s.memory (s.indices 2016)*
          NLAComplexScalarProduct.complexWord s.memory (s.indices 2017) := by
  apply Complex.ext <;>
    simp [termResult,accumulated,fields,loaded,NLAComplexScalarProduct.fields,
      NLAComplexScalarProduct.complexWord,Complex.mul_re,Complex.mul_im]

end NLADiagonalProductProgram
