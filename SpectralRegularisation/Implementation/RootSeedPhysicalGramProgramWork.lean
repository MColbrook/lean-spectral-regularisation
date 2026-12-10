module

public import SpectralRegularisation.Implementation.VectorProjectionCallerWork
public import SpectralRegularisation.Implementation.VectorTightNormalizationCallerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Fixed physical classical Gram--Schmidt with immutable original columns.
The matrix is row-major, while computed columns are stored as contiguous
rows of the transposed output. Projection and positive normalization are
the previously checked kernels; their proof credit is not repeated here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments : List Assignment := [
  .literal 92090 0,.literal 92091 1,.literal 92092 2,
  .add 92000 0 92090,.add 92001 91060 92090,.add 92002 91070 92090,
  .mul 92006 92000 92000,.mul 92006 92006 92092,
  .mul 92007 92000 92092,
  .add 92003 92002 92006,.add 92004 92003 92007,
  .add 92005 92004 92007,.literal 92010 0,
  .add 92100 0 92090,
  .add 92115 15 92090,.add 92116 16 92090,.add 92117 17 92090,
  .add 92118 18 92090,.add 92119 19 92090,.add 92120 20 92090,
  .add 92121 21 92090,.add 92122 22 92090,.add 92123 23 92090,
  .add 92124 24 92090,.add 92125 25 92090,.add 92126 26 92090,
  .add 92127 27 92090,.add 92128 28 92090,.add 92129 29 92090,
  .add 92130 30 92090,.add 92131 31 92090,.add 92145 4500 92090]

def restoreAssignments : List Assignment := [
  .add 0 92100 92090,
  .add 15 92115 92090,.add 16 92116 92090,.add 17 92117 92090,
  .add 18 92118 92090,.add 19 92119 92090,.add 20 92120 92090,
  .add 21 92121 92090,.add 22 92122 92090,.add 23 92123 92090,
  .add 24 92124 92090,.add 25 92125 92090,.add 26 92126 92090,
  .add 27 92127 92090,.add 28 92128 92090,.add 29 92129 92090,
  .add 30 92130 92090,.add 31 92131 92090,.add 4500 92145 92090,
  .add 91061 92002 92090,.add 91062 92005 92090]

def columnSetup : Program := [
  .indexMul 92020 92010 92092 1,.indexAdd 92020 92001 92020 2,
  .indexAdd 92021 92003 92090 3,.indexAdd 92022 92004 92090 4,
  .indexLiteral 92023 0 5,.halt]

def columnRound : Program := [
  .read 180 92020 1,.indexAdd 92020 92020 92091 2,.read 181 92020 3,
  .write 92021 180 4,.indexAdd 92021 92021 92091 5,.write 92021 181 6,
  .indexAdd 92021 92021 92091 7,
  .write 92022 180 8,.indexAdd 92022 92022 92091 9,.write 92022 181 10,
  .indexAdd 92022 92022 92091 11,
  .indexSub 92020 92020 92091 12,.indexAdd 92020 92020 92007 13,
  .indexAdd 92023 92023 92091 14,.halt]

def innerSetup : Program := [
  .indexLiteral 92011 0 1,.indexAdd 92012 92002 92090 2,.halt]

def projectionSetup : Program := [
  .indexAdd 86000 92000 92090 1,.indexAdd 86001 92012 92090 2,
  .indexAdd 86002 92003 92090 3,.indexAdd 86003 92004 92090 4,.halt]

def innerAdvance : Program := [
  .indexAdd 92011 92011 92091 1,.indexAdd 92012 92012 92007 2,.halt]

def normalizationSetup : Program := [
  .indexAdd 59000 92000 92090 1,.indexAdd 59001 92004 92090 2,
  .indexLiteral 59002 1 3,.indexMul 59600 92010 92007 4,
  .indexAdd 59600 92002 59600 5,.halt]

def outerAdvance : Program := [.indexAdd 92010 92010 92091 1,.halt]

def blockLengths : List ℕ := [33,1,6,1,15,3,1,5,63,3,6,277,2,22,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program saveAssignments)
  | 1 => [.indexBranchLT 92010 92000 (address 2) (address 13)]
  | 2 => call 2 3 columnSetup
  | 3 => [.indexBranchLT 92023 92000 (address 4) (address 5)]
  | 4 => call 4 3 columnRound
  | 5 => call 5 6 innerSetup
  | 6 => [.indexBranchLT 92011 92010 (address 7) (address 10)]
  | 7 => call 7 8 projectionSetup
  | 8 => call 8 9 NLAVectorProjectionProgram.projectionProgram
  | 9 => call 9 6 innerAdvance
  | 10 => call 10 11 normalizationSetup
  | 11 => call 11 12 NLAVectorTightNormalizationProgram.normalizationProgram
  | 12 => call 12 1 outerAdvance
  | 13 => call 13 14 (program restoreAssignments)
  | _ => [.halt]

def gramProgram : Program := (List.range 15).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 15).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 15).drop (b+1)).flatMap block

theorem save_length : saveAssignments.length = 32 := by decide
theorem restore_length : restoreAssignments.length = 21 := by decide

theorem tight_length : NLAVectorTightNormalizationProgram.normalizationProgram.length = 277 := by
  unfold NLAVectorTightNormalizationProgram.normalizationProgram
  simp only [List.length_flatMap]
  norm_num [List.range_succ,NLAVectorTightNormalizationProgram.block_length,
    NLAVectorTightNormalizationProgram.blockLengths]

theorem block_length (b : ℕ) (hb : b < 15) :
    (block b).length = blockLengths.getD b 0 := by
  interval_cases b <;>
    simp [block,call,NLANaturalIndexCode.program,NLANaturalIndexCode.code_length,
      save_length,restore_length,columnSetup,columnRound,innerSetup,projectionSetup,
      innerAdvance,normalizationSetup,outerAdvance,blockLengths,tight_length,
      NLAVectorProjectionProgram.projectionProgram_length]

theorem program_split (b : ℕ) (hb : b < 15) :
    gramProgram = beforeBlocks b ++ block b ++ afterBlocks b := by
  interval_cases b <;>
    simp [gramProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 15) :
    (beforeBlocks b).length = address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 15)
    (hBlock : block b = call b next kernel) :
    gramProgram = embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 15)
    (hBlock : block b = call b next kernel) (initial result : MachineState)
    (hp : initial.pc = address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0} = some result) (hh : Halted kernel result) :
    execute gramProgram (ticks+1) initial = some (callResult b next result) := by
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
    NLAToomDFSController.copy_self_execute gramProgram
      (relocateState (beforeBlocks b).length result) (address next) hFetch

theorem program_halted (s : MachineState) (hp : s.pc = address 14) : Halted gramProgram s := by
  change gramProgram[s.pc]? = some .halt
  rw [hp,program_split 14 (by decide),←beforeBlocks_length 14 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 14) (afterBlocks 14) .halt

end NLARootSeedPhysicalGramProgram
end
