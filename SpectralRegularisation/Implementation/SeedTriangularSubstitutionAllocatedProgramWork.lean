module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Fixed210-code allocated ordinary triangular substitution. Inputs0=n,
91080=T,91081=nu,31=frontier; writes S91082 and advances31 by2n^2+4.
All mutable metadata are cached and restored. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocatedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments : List Assignment := [
  .literal 100090 0,.literal 100091 1,.literal 100092 2,.literal 100093 4,
  .add 100000 0 100090,.add 100001 31 100090,
  .add 100002 91080 100090,.add 100003 91081 100090,
  .mul 100007 100000 100000,.mul 100009 100092 100007,
  .add 100004 100001 100090,.add 100005 100004 100009,.add 100006 100005 100093,
  .add 100500 0 100090,.add 100545 4500 100090]++
  (List.range 21).map (fun j=>Assignment.add (100515+j) (15+j) 100090)

def abiAssignments : List Assignment := [
  .add 101000 100000 100090,.add 101001 100002 100090,
  .add 101002 100003 100090,.add 101003 100004 100090,.add 101004 100005 100090]

def restoreAssignments : List Assignment := [
  .add 0 100500 100090,.add 4500 100545 100090]++
  (List.range 21).map (fun j=>Assignment.add (15+j) (100515+j) 100090)

def publishAssignments : List Assignment := [
  .add 31 100006 100090,.add 91082 100004 100090]

def blockLengths : List ℕ := [37,6,139,24,3,1]

def address  (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call  (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b)
    (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program saveAssignments)
  | 1 => call 1 2 (program abiAssignments)
  | 2 => call 2 3 NLASeedTriangularSubstitutionProgram.substitutionProgram
  | 3 => call 3 4 (program restoreAssignments)
  | 4 => call 4 5 (program publishAssignments)
  | _ => [.halt]

def allocatedProgram   : Program :=
  (List.range 6).flatMap (block)

def beforeBlocks   (b : ℕ) : Program :=
  ((List.range 6).take b).flatMap (block)

def afterBlocks   (b : ℕ) : Program :=
  ((List.range 6).drop (b+1)).flatMap (block)

def callResult  (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem save_length  : (saveAssignments).length=36 := rfl

theorem restore_length : restoreAssignments.length=23 := rfl

theorem block_length   (b : ℕ) (hb : b < 6) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,save_length,restore_length,
      abiAssignments,publishAssignments,NLASeedTriangularSubstitutionProgram.program_length]

theorem program_length   :
    allocatedProgram.length=210 := by
  simp [allocatedProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
    abiAssignments,publishAssignments,NLASeedTriangularSubstitutionProgram.program_length] <;> omega

theorem program_split   (b : ℕ) (hb : b < 6) :
    allocatedProgram=
      beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [allocatedProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length   (b : ℕ) (hb : b < 6) :
    (beforeBlocks b).length=address b := by
  have hl : (List.range 6).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
      abiAssignments,publishAssignments,NLASeedTriangularSubstitutionProgram.program_length,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call   (b next : ℕ) (kernel : Program)
    (hb : b < 6) (hBlock : block b=call b next kernel) :
    allocatedProgram=embedProgram (beforeBlocks b) kernel
      (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call   (b next : ℕ) (kernel : Program)
    (hb : b < 6) (hBlock : block b=call b next kernel)
    (s result : MachineState) (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (allocatedProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (allocatedProgram)[address b+result.pc]?=
    some (.copy 0 0 (address next)) at htarget
  have hjump : execute (allocatedProgram) 1
      (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s
    (relocateState (address b) result) _
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump

theorem halt_address : address 5=209 := rfl

theorem program_halted   (s : MachineState)
    (hp : s.pc=address 5) : Halted (allocatedProgram) s := by
  rw [Halted,hp,program_split 5 (by decide),
    ←beforeBlocks_length 5 (by decide)]
  simp [block]

end NLASeedTriangularSubstitutionAllocatedProgram
end
