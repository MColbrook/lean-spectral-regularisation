module

/- Attributed source port of PolynomialTallSkinnyProgramWork; original pinned source SHA256 1a78b85510356ad16f23e2d0ea952ce9e521eaa7bf8da6dd9ae46125ec1b3525. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileRuntimeWork
public import SpectralRegularisation.Implementation.NaturalTileCoverWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section

/-! Fixed row/inner-tile controller. Both covering counts are executed from
ordinary dimensions. Skinny output columns are never padded to full row order. -/
noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def setupAssignments : List Assignment := [
  .literal 15010 0,.literal 15011 1,.literal 15012 2,
  .add 15000 0 15010,.add 15001 1 15010,.add 15002 2 15010,
  .add 15003 3 15010,.add 15004 4 15010,.add 15005 5 15010,
  .add 15006 15 15010,.add 15007 16 15010,.add 15008 17 15010,.add 15009 18 15010,
  .mul 15013 15000 15000,.mul 15014 15013 15004,.mul 15015 15012 15014,
  .add 15016 15009 15010,.add 15017 15016 15015,.add 15018 15017 15015,
  .mul 15019 15003 15005,.mul 15020 15001 15019,.mul 15021 15012 15020,
  .mul 15022 15002 15004,.mul 15023 15001 15022,
  .mul 15024 15003 15004,.mul 15025 15002 15024,.add 15028 15008 15021]

def zeroAssignments : List Assignment := [.add 0 15021 15010,.add 16 15008 15010]
def rowCoverAssignments : List Assignment := [.add 1600 15001 15010,.add 1601 15000 15010]
def saveRowAssignments : List Assignment := [.add 15026 1611 15010]
def innerCoverAssignments : List Assignment := [.add 1600 15002 15010,.add 1601 15000 15010]
def saveInnerAssignments : List Assignment := [
  .add 15027 1611 15010,.literal 15100 0,.literal 15101 0]
def innerInitialAssignments : List Assignment := [.literal 15102 0,.literal 15103 0]

def leftAssignments : List Assignment := [
  .add 0 15000 15010,.add 1 15001 15010,.add 2 15002 15010,
  .add 3 15004 15010,.add 4 15004 15010,.add 5 15101 15010,.add 6 15103 15010,
  .add 7 15022 15010,.add 8 15004 15010,.add 9 15023 15010,
  .add 10 15000 15010,.literal 11 0,.add 15 15006 15010,.add 16 15016 15010]

def rightAssignments : List Assignment := [
  .add 0 15000 15010,.add 1 15002 15010,.add 2 15003 15010,
  .add 3 15004 15010,.add 4 15004 15010,.add 5 15103 15010,.literal 6 0,
  .add 7 15024 15010,.add 8 15004 15010,.add 9 15025 15010,
  .add 10 15000 15010,.literal 11 0,.add 15 15007 15010,.add 16 15017 15010]

def productAssignments : List Assignment := [
  .add 0 15000 15010,.add 1 15004 15010,.add 2 15001 15010,.add 3 15003 15010,
  .add 4 15005 15010,.add 5 15101 15010,.add 15 15016 15010,.add 16 15017 15010,
  .add 17 15008 15010,.add 18 15018 15010]

def innerAdvanceAssignments : List Assignment := [.add 15103 15103 15000]
def outerAdvanceAssignments : List Assignment := [.add 15101 15101 15000]
def returnAssignments : List Assignment := [
  .add 0 15001 15010,.add 1 15003 15010,.add 2 15005 15010,
  .add 15 15008 15010,.add 16 15028 15010]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program setupAssignments).length,
  (program zeroAssignments).length,
  (NLAZeroWordArray.zeroProgram).length,
  (program rowCoverAssignments).length,
  (NLANaturalTileCover.coverProgram).length,
  (program saveRowAssignments).length,
  (program innerCoverAssignments).length,
  (NLANaturalTileCover.coverProgram).length,
  (program saveInnerAssignments).length,
  1,
  (program innerInitialAssignments).length,
  1,
  (program leftAssignments).length,
  (NLABatchedPolynomialWindowProgram.panelProgram).length,
  (program rightAssignments).length,
  (NLABatchedPolynomialWindowProgram.panelProgram).length,
  (program productAssignments).length,
  (NLAFFTClientPolynomialProductTileProgram.productTileProgram K scheme).length,
  (program innerAdvanceAssignments).length,
  1,
  (program outerAdvanceAssignments).length,
  1,
  (program returnAssignments).length,
  1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program setupAssignments)
  | 1 => call K scheme 1 2 (program zeroAssignments)
  | 2 => call K scheme 2 3 (NLAZeroWordArray.zeroProgram)
  | 3 => call K scheme 3 4 (program rowCoverAssignments)
  | 4 => call K scheme 4 5 (NLANaturalTileCover.coverProgram)
  | 5 => call K scheme 5 6 (program saveRowAssignments)
  | 6 => call K scheme 6 7 (program innerCoverAssignments)
  | 7 => call K scheme 7 8 (NLANaturalTileCover.coverProgram)
  | 8 => call K scheme 8 9 (program saveInnerAssignments)
  | 9 => [.indexBranchLT 15100 15026 (address K scheme 10) (address K scheme 22)]
  | 10 => call K scheme 10 11 (program innerInitialAssignments)
  | 11 => [.indexBranchLT 15102 15027 (address K scheme 12) (address K scheme 20)]
  | 12 => call K scheme 12 13 (program leftAssignments)
  | 13 => call K scheme 13 14 (NLABatchedPolynomialWindowProgram.panelProgram)
  | 14 => call K scheme 14 15 (program rightAssignments)
  | 15 => call K scheme 15 16 (NLABatchedPolynomialWindowProgram.panelProgram)
  | 16 => call K scheme 16 17 (program productAssignments)
  | 17 => call K scheme 17 18 (NLAFFTClientPolynomialProductTileProgram.productTileProgram K scheme)
  | 18 => call K scheme 18 19 (program innerAdvanceAssignments)
  | 19 => [.indexAdd 15102 15102 15011 (address K scheme 11)]
  | 20 => call K scheme 20 21 (program outerAdvanceAssignments)
  | 21 => [.indexAdd 15100 15100 15011 (address K scheme 9)]
  | 22 => call K scheme 22 23 (program returnAssignments)
  | _ => [.halt]

def tallSkinnyProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 24).flatMap (block K scheme)

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 24).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 24).drop (b+1)).flatMap (block K scheme)

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address K scheme b) s with pc:=address K scheme next}

theorem block_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 24) :
    (block K scheme b).length=(blockLengths K scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 24) :
    tallSkinnyProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b := by
  interval_cases b <;>
    simp [tallSkinnyProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 24) :
    (beforeBlocks K scheme b).length=address K scheme b := by
  have hLengths : (List.range 24).map (fun i => (block K scheme i).length)=blockLengths K scheme := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 24) (hBlock : block K scheme b=call K scheme b next kernel) :
    tallSkinnyProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K scheme b hb]

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 24) (hBlock : block K scheme b=call K scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (tallSkinnyProgram K scheme) (ticks+1) s=some (callResult K scheme b next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks K scheme b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length K scheme b hb,Nat.add_zero]
  have hEmbed:=embedProgram_execute (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) ticks source result he
  rw [hStart,←program_at_call K scheme b next kernel hb hBlock] at hEmbed
  have hAt:=embedProgram_halt_target (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
    (.copy 0 0 (address K scheme next)) result hh
  rw [←program_at_call K scheme b next kernel hb hBlock,beforeBlocks_length K scheme b hb] at hAt
  change (tallSkinnyProgram K scheme)[address K scheme b+result.pc]?=
    some (.copy 0 0 (address K scheme next)) at hAt
  have hStep : execute (tallSkinnyProgram K scheme) 1 (relocateState (address K scheme b) result)=
      some (callResult K scheme b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K scheme b hb] using hStep

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address K scheme 23) : Halted (tallSkinnyProgram K scheme) s := by
  rw [Halted,hpc,program_split K scheme 23 (by decide),←beforeBlocks_length K scheme 23 (by decide)]
  simp [block]

end NLAFFTClientPolynomialTallSkinnyProgram
