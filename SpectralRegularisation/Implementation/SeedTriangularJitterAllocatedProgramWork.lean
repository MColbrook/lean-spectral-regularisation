module

public import SpectralRegularisation.Implementation.SeedTriangularJitterProgramWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Fixed127-code allocated second diagonal jitter.
Inputs Nat0=n,Nat91065=T,Nat31=frontier,REAL90000=delta.
Copies T, computesdelta/(8n), shifts its real diagonal, and gathers actual
eigenvalues. All metadata are restored before publishing91080/91081/live31. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterAllocatedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments : List Assignment := [
  .literal 100090 0,.literal 100091 1,.literal 100092 2,
  .add 100000 0 100090,.add 100001 31 100090,.add 100002 91065 100090,
  .mul 100003 100000 100000,.mul 100004 100092 100003,.mul 100005 100092 100000,
  .add 100009 100001 100004,.add 100006 100009 100005,
  .add 100007 100006 100005,.add 100008 100000 100091,
  .add 100500 0 100090,.add 100545 4500 100090]++
  (List.range 21).map (fun j=>Assignment.add (100515+j) (15+j) 100090)

def copyAssignments : List Assignment := [
  .add 0 100004 100090,.add 15 100002 100090,.add 16 100001 100090]

def gatherAssignments : List Assignment := [
  .add 0 100000 100090,.add 16 100001 100090,
  .add 17 100006 100090,.add 20 100008 100090]

def restoreAssignments : List Assignment := [
  .add 0 100500 100090,.add 4500 100545 100090]++
  (List.range 21).map (fun j=>Assignment.add (15+j) (100515+j) 100090)

def publishAssignments : List Assignment := [
  .add 31 100007 100090,.add 91080 100001 100090,.add 91081 100006 100090]

def blockLengths : List ℕ := [37,4,12,5,16,5,19,24,4,1]

def address  (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call  (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b)
    (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program saveAssignments)
  | 1 => call 1 2 (program copyAssignments)
  | 2 => call 2 3 copyWordsProgram
  | 3 => call 3 4 NLASeedTriangularJitterProgram.stepProgram
  | 4 => call 4 5 NLASeedTriangularJitterProgram.diagonalShiftProgram
  | 5 => call 5 6 (program gatherAssignments)
  | 6 => call 6 7 NLAToomStridedGather.gatherProgram
  | 7 => call 7 8 (program restoreAssignments)
  | 8 => call 8 9 (program publishAssignments)
  | _ => [.halt]

def triangularJitterProgram   : Program :=
  (List.range 10).flatMap (block)

def beforeBlocks   (b : ℕ) : Program :=
  ((List.range 10).take b).flatMap (block)

def afterBlocks   (b : ℕ) : Program :=
  ((List.range 10).drop (b+1)).flatMap (block)

def callResult  (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem save_length  : (saveAssignments).length=36 := rfl

theorem restore_length : restoreAssignments.length=23 := rfl

theorem block_length   (b : ℕ) (hb : b < 10) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,save_length,restore_length,
      copyAssignments,gatherAssignments,publishAssignments,copyWordsProgram_length,
      NLASeedTriangularJitterProgram.diagonalShiftProgram_length,NLASeedTriangularJitterProgram.stepProgram_length,NLAToomStridedGather.gatherProgram]

theorem program_length   :
    triangularJitterProgram.length=127 := by
  simp [triangularJitterProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
    copyAssignments,gatherAssignments,publishAssignments,copyWordsProgram_length,
      NLASeedTriangularJitterProgram.diagonalShiftProgram_length,NLASeedTriangularJitterProgram.stepProgram_length,NLAToomStridedGather.gatherProgram] <;> omega

theorem program_split   (b : ℕ) (hb : b < 10) :
    triangularJitterProgram=
      beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [triangularJitterProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length   (b : ℕ) (hb : b < 10) :
    (beforeBlocks b).length=address b := by
  have hl : (List.range 10).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
      copyAssignments,gatherAssignments,publishAssignments,copyWordsProgram_length,
      NLASeedTriangularJitterProgram.diagonalShiftProgram_length,NLASeedTriangularJitterProgram.stepProgram_length,NLAToomStridedGather.gatherProgram,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call   (b next : ℕ) (kernel : Program)
    (hb : b < 10) (hBlock : block b=call b next kernel) :
    triangularJitterProgram=embedProgram (beforeBlocks b) kernel
      (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call   (b next : ℕ) (kernel : Program)
    (hb : b < 10) (hBlock : block b=call b next kernel)
    (s result : MachineState) (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (triangularJitterProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (triangularJitterProgram)[address b+result.pc]?=
    some (.copy 0 0 (address next)) at htarget
  have hjump : execute (triangularJitterProgram) 1
      (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s
    (relocateState (address b) result) _
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump

theorem halt_address : address 9=126 := rfl

theorem program_halted   (s : MachineState)
    (hp : s.pc=address 9) : Halted (triangularJitterProgram) s := by
  rw [Halted,hp,program_split 9 (by decide),
    ←beforeBlocks_length 9 (by decide)]
  simp [block]

end NLASeedTriangularJitterAllocatedProgram
end
