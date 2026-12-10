module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowProgramWork
public import SpectralRegularisation.Implementation.MemoryZeroWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed139-code ordinary triangular substitution.
InputNat101000=n,101001=T,101002=nu,101003=Soutput,101004=scratch.
Actually zeroes S, writes each diagonalone, and executes descending rows.
No initialized eigenbasis or substitution trace is input. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 101090 0,.literal 101091 1,.literal 101092 2,.literal 101100 0,
  .mul 101006 101000 101000,.mul 101007 101092 101006,
  .add 0 101007 101090,.add 16 101003 101090]

def columnAssignments : List Assignment := [
  .add 101101 101100 101090,.mul 101008 101100 101000,
  .add 101009 101008 101100,.mul 101010 101092 101009,
  .add 101011 101003 101010,.add 101012 101011 101091]

def diagonalProgram : Program := [
  .literal 8 1 1,.literal 9 0 2,.write 101011 8 3,.write 101012 9 4,.halt]

def decrementAssignments : List Assignment := [.sub 101101 101101 101091]

def advanceAssignments : List Assignment := [.add 101100 101100 101091]

def blockLengths : List ℕ := [9,9,1,7,5,1,2,102,2,1]

def address  (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call  (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b)
    (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => call 1 2 NLAMemoryZero.zeroProgram
  | 2 => [.indexBranchLT 101100 101000 (address 3) (address 9)]
  | 3 => call 3 4 (program columnAssignments)
  | 4 => call 4 5 diagonalProgram
  | 5 => [.indexBranchLT 101090 101101 (address 6) (address 8)]
  | 6 => call 6 7 (program decrementAssignments)
  | 7 => call 7 5 NLASeedTriangularSubstitutionRowProgram.rowProgram
  | 8 => call 8 2 (program advanceAssignments)
  | _ => [.halt]

def substitutionProgram   : Program :=
  (List.range 10).flatMap (block)

def beforeBlocks   (b : ℕ) : Program :=
  ((List.range 10).take b).flatMap (block)

def afterBlocks   (b : ℕ) : Program :=
  ((List.range 10).drop (b+1)).flatMap (block)

def callResult  (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem setup_length : setupAssignments.length=8 := rfl

theorem diagonalProgram_length : diagonalProgram.length=5 := rfl

theorem block_length   (b : ℕ) (hb : b < 10) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,setup_length,diagonalProgram_length,columnAssignments,decrementAssignments,advanceAssignments,
      NLAMemoryZero.zeroProgram_length,NLASeedTriangularSubstitutionRowProgram.program_length]

theorem program_length   :
    substitutionProgram.length=139 := by
  simp [substitutionProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,setup_length,diagonalProgram_length,columnAssignments,decrementAssignments,advanceAssignments,
      NLAMemoryZero.zeroProgram_length,NLASeedTriangularSubstitutionRowProgram.program_length] <;> omega

theorem program_split   (b : ℕ) (hb : b < 10) :
    substitutionProgram=
      beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [substitutionProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length   (b : ℕ) (hb : b < 10) :
    (beforeBlocks b).length=address b := by
  have hl : (List.range 10).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,setup_length,diagonalProgram_length,columnAssignments,decrementAssignments,advanceAssignments,
      NLAMemoryZero.zeroProgram_length,NLASeedTriangularSubstitutionRowProgram.program_length,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call   (b next : ℕ) (kernel : Program)
    (hb : b < 10) (hBlock : block b=call b next kernel) :
    substitutionProgram=embedProgram (beforeBlocks b) kernel
      (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call   (b next : ℕ) (kernel : Program)
    (hb : b < 10) (hBlock : block b=call b next kernel)
    (s result : MachineState) (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (substitutionProgram) (ticks+1) s=some (callResult b next result) := by
  have hstart : relocateState (beforeBlocks b).length {s with pc:=0}=s := by
    change {s with pc:=(beforeBlocks b).length+0}=s
    rw [beforeBlocks_length b hb,Nat.add_zero,←hp]
  have hembed:=embedProgram_execute (beforeBlocks b) kernel
    (afterBlocks b) (.copy 0 0 (address next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call b next kernel hb hBlock] at hembed
  have htarget:=embedProgram_halt_target (beforeBlocks b) kernel
    (afterBlocks b) (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock,
    beforeBlocks_length b hb] at htarget
  change (substitutionProgram)[address b+result.pc]?=
    some (.copy 0 0 (address next)) at htarget
  have hjump : execute (substitutionProgram) 1
      (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s
    (relocateState (address b) result) _
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump

theorem halt_address : address 9=138 := rfl

theorem program_halted   (s : MachineState)
    (hp : s.pc=address 9) : Halted (substitutionProgram) s := by
  rw [Halted,hp,program_split 9 (by decide),
    ←beforeBlocks_length 9 (by decide)]
  simp [block]

end NLASeedTriangularSubstitutionProgram
end
