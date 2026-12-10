module

public import SpectralRegularisation.Implementation.VectorNormalizationProgramWork
public import SpectralRegularisation.Implementation.RootReciprocalRefinementRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorTightNormalizationProgram
open DeterministicSpectralRegularisation

def sumSetup : Program := [
  .indexLiteral 85002 0 1,
  .indexAdd 85000 59000 85002 2,
  .indexAdd 85001 59600 85002 3,
  .indexAdd 59001 59600 85002 4,
  .indexLiteral 59002 1 5,
  .halt]

def refineSetup : Program := [.copy 0 64 1,.indexLiteral 84003 7 2,.halt]

def finalScaleSetup : Program := [
  .indexAdd 59000 85000 85002 1,
  .indexAdd 59600 85001 85002 2,
  .indexAdd 15 85001 85002 3,
  .indexAdd 16 85000 85002 4,
  .literal 8 1 5,
  .div 8 8 1 6,
  .div 78 78 1 7,
  .literal 9 0 8,
  .halt]

def blockLengths : List ℕ := [173,6,17,3,43,9,25,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ → Program
  | 0 => call 0 1 NLAVectorNormalizationProgram.normalizationProgram
  | 1 => call 1 2 sumSetup
  | 2 => call 2 3 NLAVectorSquaredSumProgram.squaredSumProgram
  | 3 => call 3 4 refineSetup
  | 4 => call 4 5 NLARootReciprocalSqrt.refinementProgram
  | 5 => call 5 6 finalScaleSetup
  | 6 => call 6 7 NLAComplexPolynomialScale.scaleProgram
  | _ => [.halt]

/-- A second positive normalization uses actual bits=7 and explicit high backups.
The initial 9/8 normalization is executed and charged, preserving a linear cost. -/
def normalizationProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block
def clock (count : ℕ) : ℕ := 115*count+226

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length = blockLengths.getD b 0 := by
  interval_cases b <;> rfl

theorem program_split (b : ℕ) (hb : b < 8) :
    normalizationProgram = beforeBlocks b ++ block b ++ afterBlocks b := by
  interval_cases b <;>
    simp [normalizationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length = address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b next kernel) :
    normalizationProgram = embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b next kernel) (initial result : MachineState)
    (hp : initial.pc = address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0} = some result) (hh : Halted kernel result) :
    execute normalizationProgram (ticks+1) initial = some (callResult b next result) := by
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
    NLAToomDFSController.copy_self_execute normalizationProgram
      (relocateState (beforeBlocks b).length result) (address next) hFetch

theorem program_halted (s : MachineState) (hp : s.pc = address 7) :
    Halted normalizationProgram s := by
  change normalizationProgram[s.pc]? = some .halt
  rw [hp,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 7) (afterBlocks 7) .halt

end NLAVectorTightNormalizationProgram
end
