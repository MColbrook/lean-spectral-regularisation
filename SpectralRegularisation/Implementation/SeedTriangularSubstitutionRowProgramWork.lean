module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork
public import SpectralRegularisation.Implementation.ComplexScalarInverseWork
public import SpectralRegularisation.Implementation.ComplexScalarProductWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Fixed102-code ordinary triangular-substitution row.
Nat101000=n,101001=T,101002=nu,101003=S,101004=scratch,
101100=j,101101=i. Full-row dot, actual nu_j-T_ii, scalar inverse/product.
The four existing dot/inverse/product and natural-code proofs are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 101190 0,.literal 101191 1,.literal 101192 2,
  .mul 101110 101101 101000,.add 101111 101110 101100,
  .mul 101112 101192 101111,.add 101113 101003 101112,
  .mul 101114 101192 101110,.mul 101115 101192 101100,
  .add 101116 101110 101101,.mul 101117 101192 101116,
  .add 101118 101001 101117,.add 101119 101118 101191,
  .add 101120 101002 101115,.add 101121 101120 101191,
  .add 101005 101004 101192,.add 101122 101005 101191,
  .add 0 101000 101190,.add 1 101000 101190,
  .add 15 101001 101114,.add 16 101003 101115,.add 17 101004 101190]

def denominatorProgram : Program := [
  .read 20 101118 1,.read 21 101119 2,.read 22 101120 3,.read 23 101121 4,
  .sub 24 22 20 5,.sub 25 23 21 6,.write 101005 24 7,.write 101122 25 8,.halt]

def inverseAssignments : List Assignment := [
  .add 16 101005 101190,.add 17 101005 101190]

def productAssignments : List Assignment := [
  .add 16 101004 101190,.add 17 101005 101190,.add 18 101113 101190]

def blockLengths : List ℕ := [23,30,9,3,15,4,17,1]

def address  (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call  (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b)
    (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program setupAssignments)
  | 1 => call 1 2 NLAOrdinaryComplexDotProgram.dotProgram
  | 2 => call 2 3 denominatorProgram
  | 3 => call 3 4 (program inverseAssignments)
  | 4 => call 4 5 NLAComplexScalarInverse.scalarInverseProgram
  | 5 => call 5 6 (program productAssignments)
  | 6 => call 6 7 NLAComplexScalarProduct.scalarProductProgram
  | _ => [.halt]

def rowProgram   : Program :=
  (List.range 8).flatMap (block)

def beforeBlocks   (b : ℕ) : Program :=
  ((List.range 8).take b).flatMap (block)

def afterBlocks   (b : ℕ) : Program :=
  ((List.range 8).drop (b+1)).flatMap (block)

def callResult  (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem setup_length : setupAssignments.length=22 := rfl

theorem denominatorProgram_length : denominatorProgram.length=9 := rfl

theorem block_length   (b : ℕ) (hb : b < 8) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,setup_length,denominatorProgram_length,inverseAssignments,productAssignments,
      NLAOrdinaryComplexDotProgram.length,NLAComplexScalarInverse.scalarInverseProgram_length,NLAComplexScalarProduct.scalarProductProgram_length]

theorem program_length   :
    rowProgram.length=102 := by
  simp [rowProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,setup_length,denominatorProgram_length,inverseAssignments,productAssignments,
      NLAOrdinaryComplexDotProgram.length,NLAComplexScalarInverse.scalarInverseProgram_length,NLAComplexScalarProduct.scalarProductProgram_length] <;> omega

theorem program_split   (b : ℕ) (hb : b < 8) :
    rowProgram=
      beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [rowProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length   (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length=address b := by
  have hl : (List.range 8).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,setup_length,denominatorProgram_length,inverseAssignments,productAssignments,
      NLAOrdinaryComplexDotProgram.length,NLAComplexScalarInverse.scalarInverseProgram_length,NLAComplexScalarProduct.scalarProductProgram_length,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call   (b next : ℕ) (kernel : Program)
    (hb : b < 8) (hBlock : block b=call b next kernel) :
    rowProgram=embedProgram (beforeBlocks b) kernel
      (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call   (b next : ℕ) (kernel : Program)
    (hb : b < 8) (hBlock : block b=call b next kernel)
    (s result : MachineState) (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (rowProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (rowProgram)[address b+result.pc]?=
    some (.copy 0 0 (address next)) at htarget
  have hjump : execute (rowProgram) 1
      (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s
    (relocateState (address b) result) _
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump

theorem halt_address : address 7=101 := rfl

theorem program_halted   (s : MachineState)
    (hp : s.pc=address 7) : Halted (rowProgram) s := by
  rw [Halted,hp,program_split 7 (by decide),
    ←beforeBlocks_length 7 (by decide)]
  simp [block]

end NLASeedTriangularSubstitutionRowProgram
end
