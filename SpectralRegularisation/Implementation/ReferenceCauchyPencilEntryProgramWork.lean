module

public import SpectralRegularisation

@[expose] public section

/-! Frontend leaf. An ordinary scalar-Cauchy result vector is scattered into one entry of
each small I-S matrix. The diagonal bit is computed by actual index comparisons, not
supplied as a word or oracle. Inputs:43000=N,43001=k,43002=row,43003=column,43004=values,
43005=matrix table. The table is node-major, row-major within each node. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation

def entryProgram : Program := [
  .indexLiteral 43007 0 1,
  .indexLiteral 43008 1 2,
  .indexLiteral 43009 2 3,
  .indexAdd 43010 43007 43007 4,
  .literal 0 0 5,
  .indexBranchLT 43002 43003 6 8,
  .literal 2 0 7,
  .copy 0 0 11,
  .indexBranchLT 43003 43002 6 9,
  .literal 2 1 10,
  .copy 0 0 11,
  .indexBranchLT 43010 43000 12 30,
  .indexMul 43011 43010 43009 13,
  .indexAdd 43011 43011 43004 14,
  .indexAdd 43012 43011 43008 15,
  .read 8 43011 16,
  .read 9 43012 17,
  .sub 8 2 8 18,
  .sub 9 0 9 19,
  .indexMul 43013 43010 43001 20,
  .indexAdd 43013 43013 43002 21,
  .indexMul 43013 43013 43001 22,
  .indexAdd 43013 43013 43003 23,
  .indexMul 43013 43013 43009 24,
  .indexAdd 43013 43013 43005 25,
  .indexAdd 43014 43013 43008 26,
  .write 43013 8 27,
  .write 43014 9 28,
  .indexAdd 43010 43010 43008 29,
  .copy 0 0 11,
  .halt]

def diagonalWord (row column : ℕ) : ℝ := if row=column then 1 else 0

def constantsReady (s : MachineState) : MachineState :=
  { s with
    pc:=5
    indices:=Function.update (Function.update (Function.update (Function.update
      s.indices 43007 0) 43008 1) 43009 2) 43010 0
    registers:=Function.update s.registers 0 0 }

def entryReady (s : MachineState) : MachineState :=
  { constantsReady s with
    pc:=11
    registers:=Function.update (constantsReady s).registers 2
      (diagonalWord (s.indices 43002) (s.indices 43003)) }

theorem entryProgram_length : entryProgram.length=31 := by rfl

theorem constantsReady_execute (s : MachineState) (hp : s.pc=0) :
    execute entryProgram 5 s=some (constantsReady s) := by
  simp [execute,step,entryProgram,hp,constantsReady]

theorem diagonal_ready_execute (s : MachineState) :
    ∃ ticks,execute entryProgram ticks (constantsReady s)=some (entryReady s) ∧ ticks≤4 := by
  by_cases hLeft : s.indices 43002 < s.indices 43003
  · have hNe : s.indices 43002≠s.indices 43003 := by omega
    refine ⟨3,?_,by omega⟩
    simp [execute,step,entryProgram,constantsReady,entryReady,diagonalWord,hLeft,hNe]
  · by_cases hRight : s.indices 43003 < s.indices 43002
    · have hNe : s.indices 43002≠s.indices 43003 := by omega
      refine ⟨4,?_,by omega⟩
      simp [execute,step,entryProgram,constantsReady,entryReady,diagonalWord,hLeft,hRight,hNe]
    · have hEqual : s.indices 43002=s.indices 43003 := by omega
      refine ⟨4,?_,by omega⟩
      simp [execute,step,entryProgram,constantsReady,entryReady,diagonalWord,hLeft,hRight,hEqual]

theorem entryReady_execute (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,execute entryProgram ticks s=some (entryReady s) ∧ ticks≤9 := by
  obtain ⟨td,hd,hClock⟩:=diagonal_ready_execute s
  refine ⟨5+td,?_,by omega⟩
  rw [execute_add,constantsReady_execute s hp,Option.bind_some]
  exact hd

end NLAReferenceCauchyPencilEntry
