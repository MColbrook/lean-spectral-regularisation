module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeExecutionWork
public import SpectralRegularisation.Implementation.SeedEigenvectorWorkspaceWork
public import SpectralRegularisation.Implementation.RootSeedOrdinaryMatrixProductWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Fixed frontier allocator, exact descending-V builder and matrix product.
Inputs Nat0=n,Nat29=R_H,Nat91051=nodes,Nat31=live frontier.
The ordinary cubic matrix program is fixed and has no runtime backend parameter. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirectProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments : List Assignment := [
  .literal 99990 0,.literal 99991 1,.literal 99992 2,
  .add 99000 0 99990,.add 99001 29 99990,.add 99002 91051 99990,.add 99003 31 99990,
  .mul 99004 99000 99000,.mul 99005 99992 99004,
  .add 99006 99003 99005,.add 99007 99006 99005,
  .add 98000 99000 99990,.add 98001 99002 99990,.add 98002 99003 99990,
  .add 99500 0 99990,.add 99545 4500 99990]++
  (List.range 21).map (fun j=>Assignment.add (99515+j) (15+j) 99990)

def matrixAssignments : List Assignment := [
  .add 47000 99000 99990,.add 47001 99000 99990,
  .add 47002 99001 99990,.add 47003 99003 99990,.add 47004 99006 99990]

def restoreAssignments : List Assignment := [
  .add 0 99500 99990,.add 4500 99545 99990]++
  (List.range 21).map (fun j=>Assignment.add (15+j) (99515+j) 99990)

def publishAssignments : List Assignment := [
  .add 31 99007 99990,.add 91060 99006 99990,.add 91070 99007 99990]

def blockLengths : List ℕ := [38,62,6,NLAOrdinaryRectangularProductProgram.matrixProgram.length,24,4,1]

def address  (b : ℕ) : ℕ := ((blockLengths).take b).sum

def call  (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b)
    (.copy 0 0 (address next)))

def block   : ℕ → Program
  | 0 => call 0 1 (program (saveAssignments))
  | 1 => call 1 2 NLASeedDescendingVandermondeProgram.vandermondeProgram
  | 2 => call 2 3 (program matrixAssignments)
  | 3 => call 3 4 NLAOrdinaryRectangularProductProgram.matrixProgram
  | 4 => call 4 5 (program restoreAssignments)
  | 5 => call 5 6 (program publishAssignments)
  | _ => [.halt]

def eigenvectorProgram   : Program :=
  (List.range 7).flatMap (block)

def beforeBlocks   (b : ℕ) : Program :=
  ((List.range 7).take b).flatMap (block)

def afterBlocks   (b : ℕ) : Program :=
  ((List.range 7).drop (b+1)).flatMap (block)

def callResult  (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem save_length  : (saveAssignments).length=37 := rfl

theorem restore_length : restoreAssignments.length=23 := rfl

theorem block_length   (b : ℕ) (hb : b < 7) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,save_length,restore_length,
      matrixAssignments,publishAssignments,NLASeedDescendingVandermondeProgram.program_length]

theorem program_length   :
    (eigenvectorProgram).length=135+NLAOrdinaryRectangularProductProgram.matrixProgram.length := by
  simp [eigenvectorProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
    matrixAssignments,publishAssignments,NLASeedDescendingVandermondeProgram.program_length]
  omega

theorem program_split   (b : ℕ) (hb : b < 7) :
    eigenvectorProgram=
      beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [eigenvectorProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length   (b : ℕ) (hb : b < 7) :
    (beforeBlocks b).length=address b := by
  have hl : (List.range 7).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,
      matrixAssignments,publishAssignments,NLASeedDescendingVandermondeProgram.program_length,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call   (b next : ℕ) (kernel : Program)
    (hb : b < 7) (hBlock : block b=call b next kernel) :
    eigenvectorProgram=embedProgram (beforeBlocks b) kernel
      (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call   (b next : ℕ) (kernel : Program)
    (hb : b < 7) (hBlock : block b=call b next kernel)
    (s result : MachineState) (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (eigenvectorProgram) (ticks+1) s=some (callResult b next result) := by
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
  change (eigenvectorProgram)[address b+result.pc]?=
    some (.copy 0 0 (address next)) at htarget
  have hjump : execute (eigenvectorProgram) 1
      (relocateState (address b) result)=some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s
    (relocateState (address b) result) _
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump

theorem program_halted   (s : MachineState)
    (hp : s.pc=address 6) : Halted (eigenvectorProgram) s := by
  rw [Halted,hp,program_split 6 (by decide),
    ←beforeBlocks_length 6 (by decide)]
  simp [block]

end NLASeedEigenvectorDirectProgram
end
