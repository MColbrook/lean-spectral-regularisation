module

public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork
public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramProgramWork

@[expose] public section

/-! Fixed row scaling for the explicit GS dual. Input94620=n,
94621=the stored U-transpose,94622=an existing U-conjugate-transpose.
Each row divisor is the actually executed squared sum of its U column. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def initialAssignments : List Assignment := [
  .literal 94690 0,.literal 94691 1,.literal 94692 2,
  .literal 94603 0,.mul 94607 94620 94692]

def sumSetup : Program := [
  .indexMul 94604 94603 94607 1,
  .indexAdd 59001 94621 94604 2,
  .indexAdd 94605 94622 94604 3,
  .indexAdd 59000 94620 94690 4,.indexLiteral 59002 1 5,.halt]

def scaleSetup : Program := [
  .indexAdd 15 94605 94690 1,.indexAdd 16 94620 94690 2,
  .copy 8 64 3,.literal 9 0 4,.halt]

def rowAdvance : Program := [.indexAdd 94603 94603 94691 1,.halt]

def blockLengths : List ℕ := [6,1,6,17,5,25,2,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ → Program
  | 0 => call 0 1 (program initialAssignments)
  | 1 => [.indexBranchLT 94603 94620 (address 2) (address 7)]
  | 2 => call 2 3 sumSetup
  | 3 => call 3 4 NLAVectorSquaredSumProgram.squaredSumProgram
  | 4 => call 4 5 scaleSetup
  | 5 => call 5 6 NLAComplexPolynomialScale.scaleProgram
  | 6 => call 6 1 rowAdvance
  | _ => [.halt]

def dualRowsProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length = blockLengths.getD b 0 := by
  interval_cases b <;> rfl

theorem program_split (b : ℕ) (hb : b < 8) :
    dualRowsProgram = beforeBlocks b ++ block b ++ afterBlocks b := by
  interval_cases b <;>
    simp [dualRowsProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length = address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b next kernel) :
    dualRowsProgram = embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b next kernel) (initial result : MachineState)
    (hp : initial.pc = address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0} = some result) (hh : Halted kernel result) :
    execute dualRowsProgram (ticks+1) initial = some (callResult b next result) := by
  let start : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length start = initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0} = initial
    rw [Nat.add_zero,←hp]
  have hRun := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks start result he
  rw [←program_at_call b next kernel hb hBlock,hStart] at hRun
  have hFetch := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length b hb] using
    NLAToomDFSController.copy_self_execute dualRowsProgram
      (relocateState (beforeBlocks b).length result) (address next) hFetch

theorem guard_execution (s : MachineState) (hp : s.pc = address 1) :
    execute dualRowsProgram 1 s = some {s with
      pc := if s.indices 94603 < s.indices 94620 then address 2 else address 7} := by
  have hFetch : dualRowsProgram[s.pc]? =
      some (.indexBranchLT 94603 94620 (address 2) (address 7)) := by
    rw [hp,program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using instruction_at_prefix
      (beforeBlocks 1) (afterBlocks 1) (.indexBranchLT 94603 94620 (address 2) (address 7))
  simp [execute,step,hFetch]

theorem program_halted (s : MachineState) (hp : s.pc = address 7) : Halted dualRowsProgram s := by
  change dualRowsProgram[s.pc]? = some .halt
  rw [hp,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 7) (afterBlocks 7) .halt

end NLARootSeedDualRowsProgram
end
