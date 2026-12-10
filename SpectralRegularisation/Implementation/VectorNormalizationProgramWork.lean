module

public import SpectralRegularisation.Implementation.VectorComponentMaxRootWork
public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootDyadicNormRootWork
public import SpectralRegularisation.Implementation.NormBisectionRootWork
public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationProgram
open DeterministicSpectralRegularisation

def gatherSetup : Program := [
  .indexLiteral 59690 0 1,
  .indexAdd 0 59000 59690 2,
  .indexAdd 16 59001 59690 3,
  .indexAdd 17 59600 59690 4,
  .indexAdd 20 59002 59690 5,
  .halt]

def firstScaleSetup : Program := [
  .indexAdd 15 59600 59690 1,
  .indexAdd 16 59000 59690 2,
  .copy 8 70 3,
  .literal 9 0 4,
  .halt]

def sumSetup : Program := [
  .indexAdd 59001 59600 59690 1,
  .indexLiteral 59002 1 2,
  .halt]

def normSetup : Program := [.copy 0 64 1,.halt]

def finalScaleSetup : Program := [
  .indexAdd 15 59600 59690 1,
  .indexAdd 16 59000 59690 2,
  .copy 78 1 3,
  .copy 8 1 4,
  .literal 9 0 5,
  .halt]

def blockLengths : List ℕ := [
  26,6,19,5,25,3,17,2,16,22,6,25,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 NLAVectorComponentMaxProgram.maxProgram
  | 1 => call 1 2 gatherSetup
  | 2 => call 2 3 NLAToomStridedGather.gatherProgram
  | 3 => call 3 4 firstScaleSetup
  | 4 => call 4 5 NLAComplexPolynomialScale.scaleProgram
  | 5 => call 5 6 sumSetup
  | 6 => call 6 7 NLAVectorSquaredSumProgram.squaredSumProgram
  | 7 => call 7 8 normSetup
  | 8 => call 8 9 NLARootDyadicNormEstimate.normProgram
  | 9 => call 9 10 NLANormBisectionProgram.bisectionProgram
  | 10 => call 10 11 finalScaleSetup
  | 11 => call 11 12 NLAComplexPolynomialScale.scaleProgram
  | _ => [.halt]

/-- A fixed program. It receives only the count, source, stride, and destination. -/
def normalizationProgram : Program := (List.range 13).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 13).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 13).drop (b+1)).flatMap block

def clock (count : ℕ) : ℕ := 79*count+106

theorem block_length (b : ℕ) (hb : b < 13) :
    (block b).length = blockLengths.getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,gatherSetup,firstScaleSetup,sumSetup,normSetup,finalScaleSetup,
      NLAVectorComponentMaxProgram.maxProgram,NLAToomStridedGather.gatherProgram,
      NLAComplexPolynomialScale.scaleProgram,NLAVectorSquaredSumProgram.squaredSumProgram,
      NLARootDyadicNormEstimate.normProgram,NLANormBisectionProgram.bisectionProgram]

theorem program_split (b : ℕ) (hb : b < 13) :
    normalizationProgram = beforeBlocks b ++ block b ++ afterBlocks b := by
  interval_cases b <;>
    simp [normalizationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 13) :
    (beforeBlocks b).length = address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block b = call b next kernel) :
    normalizationProgram = embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 13)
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

theorem program_halted (s : MachineState) (hp : s.pc = address 12) :
    Halted normalizationProgram s := by
  change normalizationProgram[s.pc]? = some .halt
  rw [hp,program_split 12 (by decide),←beforeBlocks_length 12 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 12) (afterBlocks 12) .halt

end NLAVectorNormalizationProgram
end
