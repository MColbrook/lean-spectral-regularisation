module

public import SpectralRegularisation.Implementation.VectorNormalizationRootWork
public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootSeedDualRowsProgramWork

@[expose] public section

/-! One fixed all-column normalization loop. The existing normalization56
kernel writes a contiguous normalized transpose row and returns its positive
scale in REAL70*REAL78. We save that exact product in REAL77, divide the
corresponding dual row by its reciprocal, and store the positive real factor.
The charged-call proof is adapted from the reviewed physical dual-row
compiler; all imported normalization/scaling work receives no repeated credit.

Raw inputs:103020=n,103021=source transpose,103022=normalized transpose,
103023=copied dual,103024=factors. Scratch103000..103999. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def initialAssignments : List Assignment := [
  .literal 103090 0,.literal 103091 1,.literal 103092 2,
  .literal 103003 0,.mul 103007 103020 103092]

def rowSetup : Program := [
  .indexMul 103004 103003 103007 1,
  .indexAdd 59001 103021 103004 2,
  .indexAdd 59600 103022 103004 3,
  .indexAdd 103008 103023 103004 4,
  .indexMul 103009 103003 103092 5,
  .indexAdd 103010 103024 103009 6,
  .indexAdd 103011 103010 103091 7,
  .indexAdd 59000 103020 103090 8,
  .indexLiteral 59002 1 9,.halt]

def scaleSetup : Program := [
  .indexAdd 15 103008 103090 1,
  .indexAdd 16 103020 103090 2,
  .mul 77 70 78 3,.literal 76 1 4,
  .div 8 76 77 5,.literal 9 0 6,.halt]

def factorStore : Program := [
  .write 103010 77 1,.literal 76 0 2,.write 103011 76 3,.halt]

def rowAdvance : Program := [.indexAdd 103003 103003 103091 1,.halt]

def blockLengths : List ℕ := [
  6,1,10,NLAVectorNormalizationProgram.normalizationProgram.length,
  7,NLAComplexPolynomialScale.scaleProgram.length,4,2,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program initialAssignments)
  | 1 => [.indexBranchLT 103003 103020 (address 2) (address 8)]
  | 2 => call 2 3 rowSetup
  | 3 => call 3 4 NLAVectorNormalizationProgram.normalizationProgram
  | 4 => call 4 5 scaleSetup
  | 5 => call 5 6 NLAComplexPolynomialScale.scaleProgram
  | 6 => call 6 7 factorStore
  | 7 => call 7 1 rowAdvance
  | _ => [.halt]

def rowsProgram : Program := (List.range 9).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 9).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem block_length (b : ℕ) (hb : b < 9) :
    (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,initialAssignments,program,
    rowSetup,scaleSetup,factorStore,rowAdvance] <;> rfl

theorem program_split (b : ℕ) (hb : b < 9) :
    rowsProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [rowsProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 9) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 9)
    (hBlock : block b=call b next kernel) :
    rowsProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 9)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute rowsProgram (ticks+1) initial=some (callResult b next result) := by
  let start : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length start=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks start result he
  rw [←program_at_call b next kernel hb hBlock,hStart] at hRun
  have hFetch := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length b hb] using
    NLAToomDFSController.copy_self_execute rowsProgram
      (relocateState (beforeBlocks b).length result) (address next) hFetch

theorem guard_execution (s : MachineState) (hp : s.pc=address 1) :
    execute rowsProgram 1 s=some {s with
      pc := if s.indices 103003 < s.indices 103020 then address 2 else address 8} := by
  have hFetch : rowsProgram[s.pc]?=
      some (.indexBranchLT 103003 103020 (address 2) (address 8)) := by
    rw [hp,program_split 1 (by decide),←beforeBlocks_length 1 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using instruction_at_prefix
      (beforeBlocks 1) (afterBlocks 1) (.indexBranchLT 103003 103020 (address 2) (address 8))
  simp [execute,step,hFetch]

theorem program_halted (s : MachineState) (hp : s.pc=address 8) :
    Halted rowsProgram s := by
  change rowsProgram[s.pc]?=some .halt
  rw [hp,program_split 8 (by decide),←beforeBlocks_length 8 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 8) (afterBlocks 8) .halt

end NLARootSeedColumnNormalizationProgram
end
