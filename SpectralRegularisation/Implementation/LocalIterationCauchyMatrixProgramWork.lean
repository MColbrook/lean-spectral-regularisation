module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryExecutionWork

@[expose] public section

/-! Fixed nested ordinary loops over independent left/right ranks.
Each body call executes the checked scalar Cauchy caller and two copies.
The code tracks row/column counters and entry offsets; it never divides a
runtime natural index. Generic relocation proofs are attributed ports of
NLAOrdinaryRectangularTransposeProgram, with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Input ABI is the actual output of the rectangular weights prefix:
0=n,1=r,2=s,15=poles,16=Qᵀ,17=Sᴴ,18=queries,19=m,31=frontier.
Outer-loop private Nat112880..112899; entry metadata112600..112612. -/
def initialAssignments : List Assignment := [
  .literal 112890 0,.literal 112891 1,.literal 112892 2,
  .add 112600 0 112890,.add 112601 1 112890,.add 112602 2 112890,
  .add 112603 19 112890,.add 112604 15 112890,.add 112605 16 112890,
  .add 112606 17 112890,.add 112607 18 112890,.add 112880 31 112890,
  .mul 112881 112603 112601,.mul 112884 112881 112602,
  .mul 112889 112884 112892,.add 112882 112880 112889,
  .mul 112893 112889 112892,.add 112608 112880 112893,
  .add 112609 112880 112890,.add 112610 112882 112890,
  .literal 112611 0,.literal 112612 0,
  .mul 112886 112603 112892,.mul 112887 112600 112892,
  .literal 112888 0,.mul 112885 112601 112602,.add 112883 112608 112890]
def resetAssignments : List Assignment := [.literal 112612 0]
def advanceAssignments : List Assignment := [
  .add 112608 17 112890,.add 112612 112612 112891,
  .add 112609 112609 112886,.add 112610 112610 112886,
  .add 112888 112888 112891]
def outerAssignments : List Assignment := [.add 112611 112611 112891]
def returnAssignments : List Assignment := [
  .add 0 112603 112890,.add 1 112602 112890,.add 2 112601 112890,
  .add 15 112880 112890,.add 16 112882 112890,
  .add 17 112608 112890,.add 31 112608 112890]
def kernelBlockLengths (kernel : Program) : List ℕ := [(program initialAssignments).length,1,
  (program resetAssignments).length,1,kernel.length,
  (program advanceAssignments).length,(program outerAssignments).length,
  (program returnAssignments).length,1]
def kernelAddress (kernel : Program) (b : ℕ) : ℕ := (kernelBlockLengths kernel |>.take b).sum
def kernelCall (layout : Program) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (kernelAddress layout b) (.copy 0 0 (kernelAddress layout next)))
def kernelBlock (kernel : Program) : ℕ → Program
  | 0 => kernelCall kernel 0 1 (program initialAssignments)
  | 1 => [.indexBranchLT 112611 112602 (kernelAddress kernel 2) (kernelAddress kernel 7)]
  | 2 => kernelCall kernel 2 3 (program resetAssignments)
  | 3 => [.indexBranchLT 112612 112601 (kernelAddress kernel 4) (kernelAddress kernel 6)]
  | 4 => kernelCall kernel 4 5 kernel
  | 5 => kernelCall kernel 5 3 (program advanceAssignments)
  | 6 => kernelCall kernel 6 1 (program outerAssignments)
  | 7 => kernelCall kernel 7 8 (program returnAssignments)
  | _ => [.halt]
def kernelBefore (kernel : Program) (b : ℕ) : Program :=
  ((List.range 9).take b).flatMap (kernelBlock kernel)
def kernelAfter (kernel : Program) (b : ℕ) : Program :=
  ((List.range 9).drop (b+1)).flatMap (kernelBlock kernel)
def blockLengths : List ℕ := kernelBlockLengths NLALocalIterationCauchyEntryProgram.entryProgram
def address (b : ℕ) : ℕ := kernelAddress NLALocalIterationCauchyEntryProgram.entryProgram b
def call (b next : ℕ) (kernel : Program) : Program :=
  kernelCall NLALocalIterationCauchyEntryProgram.entryProgram b next kernel
def block (b : ℕ) : Program := kernelBlock NLALocalIterationCauchyEntryProgram.entryProgram b
def matrixProgram : Program := (List.range 9).flatMap block
def beforeBlocks (b : ℕ) : Program := kernelBefore NLALocalIterationCauchyEntryProgram.entryProgram b
def afterBlocks (b : ℕ) : Program := kernelAfter NLALocalIterationCauchyEntryProgram.entryProgram b
def callResult (_b next : ℕ) (t : MachineState) : MachineState := {t with pc:=address next}
def prepared (b next : ℕ) (args : List Assignment) (t : MachineState) : MachineState :=
  callResult b next (run args {t with pc:=0})
def outerGuard (t : MachineState) : MachineState :=
  {t with pc:=if t.indices 112611<t.indices 112602 then address 2 else address 7}
def innerGuard (t : MachineState) : MachineState :=
  {t with pc:=if t.indices 112612<t.indices 112601 then address 4 else address 6}
def clock (n r s m : ℕ) : ℕ :=
  r*s*(NLALocalIterationCauchyEntryProgram.clock n m+8)+6*s+37

theorem metadata_lengths : initialAssignments.length=27 ∧ resetAssignments.length=1 ∧
    advanceAssignments.length=5 ∧ outerAssignments.length=1 ∧ returnAssignments.length=7 := by
  decide

/-- Abstract-kernel first: no closed Cauchy program is reduced to prove lengths. -/
theorem kernel_block_length (kernel : Program) (b : ℕ) (hb : b<9) :
    (kernelBlock kernel b).length=(kernelBlockLengths kernel).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]
theorem kernel_before_length (kernel : Program) (b : ℕ) (hb : b<9) :
    (kernelBefore kernel b).length=kernelAddress kernel b := by
  interval_cases b <;>
    simp [kernelBefore,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]
theorem block_length (b : ℕ) (hb : b<9) :
    (block b).length=blockLengths.getD b 0 :=
  kernel_block_length NLALocalIterationCauchyEntryProgram.entryProgram b hb
theorem root_split (b : ℕ) (hb : b<9) :
    matrixProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [matrixProgram,beforeBlocks,afterBlocks,kernelBefore,kernelAfter,block,
      List.range_succ,List.append_assoc]
theorem beforeBlocks_length (b : ℕ) (hb : b<9) :
    (beforeBlocks b).length=address b :=
  kernel_before_length NLALocalIterationCauchyEntryProgram.entryProgram b hb
theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block b=call b next kernel) :
    matrixProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,kernelCall,address,embedProgram,beforeBlocks_length b hb]
theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute matrixProgram (ticks+1) initial=some (callResult b next result) := by
  let source:MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [←root_at_call b next kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←root_at_call b next kernel hb hBlock] at hFetch
  change matrixProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute matrixProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult b next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn
theorem outer_guard_execute (t : MachineState) (hpc : t.pc=address 1) :
    execute matrixProgram 1 t=some (outerGuard t) := by
  have hFetch : matrixProgram[address 1]?=
      some (.indexBranchLT 112611 112602 (address 2) (address 7)) := by
    rw [root_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
    simpa only [block,kernelBlock,address,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks 1) (afterBlocks 1)
        (.indexBranchLT 112611 112602 (address 2) (address 7))
  simp [execute,step,hpc,hFetch,outerGuard]
theorem inner_guard_execute (t : MachineState) (hpc : t.pc=address 3) :
    execute matrixProgram 1 t=some (innerGuard t) := by
  have hFetch : matrixProgram[address 3]?=
      some (.indexBranchLT 112612 112601 (address 4) (address 6)) := by
    rw [root_split 3 (by decide),←beforeBlocks_length 3 (by decide)]
    simpa only [block,kernelBlock,address,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks 3) (afterBlocks 3)
        (.indexBranchLT 112612 112601 (address 4) (address 6))
  simp [execute,step,hpc,hFetch,innerGuard]
theorem root_halted (t : MachineState) (hpc : t.pc=address 8) : Halted matrixProgram t := by
  change matrixProgram[t.pc]?=some .halt
  rw [hpc,root_split 8 (by decide),←beforeBlocks_length 8 (by decide)]
  simpa only [block,kernelBlock,address,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 8) (afterBlocks 8) .halt

end NLALocalIterationCauchyMatrixProgram
end

