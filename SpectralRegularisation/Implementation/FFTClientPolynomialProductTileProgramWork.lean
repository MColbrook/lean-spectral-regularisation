module

/- Attributed source port of PolynomialProductTileProgramWork; original pinned source SHA256 dab762891685f40744da0cfa741b215919d8fbdbcd99b544fb34d2241dcb6a87. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientRawExecutionWork
public import SpectralRegularisation.Implementation.PolynomialTileAccumulateRuntimeWork

@[expose] public section

/-! One fixed coefficient-product/crop/accumulate controller for a skinny
output tile. Input words contain both ordinary square operand panels. The
interpolated product and its retained coefficient prefix are computed here.
Exhausted square-product workspace is reused after its live coefficient table. -/
noncomputable section
namespace NLAFFTClientPolynomialProductTileProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
variable {q R : ℕ}

def setupAssignments : List Assignment := [
  .literal 14010 0,.literal 14011 1,.literal 14012 2,.literal 14022 3,
  .add 14000 0 14010,.add 14001 1 14010,.add 14002 2 14010,
  .add 14003 3 14010,.add 14004 4 14010,.add 14005 5 14010,
  .add 14006 15 14010,.add 14007 16 14010,.add 14008 17 14010,.add 14009 18 14010,
  .mul 14013 14000 14000,.mul 14021 14012 14001,.add 14014 14021 14011,
  .mul 14032 14013 14014,.mul 14016 14012 14032,
  .mul 14023 14022 14016,.add 14017 14009 14023,
  .mul 14024 14000 14014,.add 14025 14024 14004,.mul 14026 14012 14025,
  .add 14027 14017 14016,.add 14018 14027 14026,
  .mul 14028 14013 14004,.mul 14029 14012 14028,
  .add 14019 14018 14029,.add 14033 14019 14029]

def productAssignments : List Assignment := [
  .add 0 14000 14010,.add 1 14001 14010,.add 15 14006 14010,
  .add 16 14007 14010,.add 17 14009 14010]

def cropAssignments : List Assignment := [
  .add 0 14000 14010,.add 1 14000 14010,.add 2 14000 14010,
  .add 3 14004 14010,.add 4 14004 14010,.literal 5 0,.literal 6 0,
  .add 7 14024 14010,.add 8 14014 14010,.add 9 14032 14010,
  .add 10 14000 14010,.literal 11 0,.add 15 14017 14010,.add 16 14018 14010]

def accumulateAssignments : List Assignment := [
  .add 0 14000 14010,.add 1 14002 14010,.add 2 14003 14010,
  .add 3 14004 14010,.add 4 14005 14010,.add 15 14018 14010,
  .add 16 14008 14010,.add 17 14019 14010]

def returnAssignments : List Assignment := [
  .add 0 14002 14010,.add 1 14003 14010,.add 2 14004 14010,
  .add 15 14008 14010,.add 16 14033 14010]

def blockLengths (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (program setupAssignments).length,(program productAssignments).length,
  (NLAFFTClientPolynomialMatrixCoefficientProgram.coefficientProgram K scheme).length,
  (program cropAssignments).length,NLABatchedPolynomialWindowProgram.panelProgram.length,
  (program accumulateAssignments).length,NLAPolynomialTileAccumulateProgram.tileProgram.length,
  (program returnAssignments).length,1]

def address (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths K scheme).take b).sum

def call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address K scheme b) (.copy 0 0 (address K scheme next)))

def block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call K scheme 0 1 (program setupAssignments)
  | 1 => call K scheme 1 2 (program productAssignments)
  | 2 => call K scheme 2 3 (NLAFFTClientPolynomialMatrixCoefficientProgram.coefficientProgram K scheme)
  | 3 => call K scheme 3 4 (program cropAssignments)
  | 4 => call K scheme 4 5 NLABatchedPolynomialWindowProgram.panelProgram
  | 5 => call K scheme 5 6 (program accumulateAssignments)
  | 6 => call K scheme 6 7 NLAPolynomialTileAccumulateProgram.tileProgram
  | 7 => call K scheme 7 8 (program returnAssignments)
  | _ => [.halt]

def productTileProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 9).flatMap (block K scheme)

def beforeBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 9).take b).flatMap (block K scheme)

def afterBlocks (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 9).drop (b+1)).flatMap (block K scheme)

def callResult (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address K scheme b) s with pc:=address K scheme next}

theorem block_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 9) :
    (block K scheme b).length=(blockLengths K scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 9) :
    productTileProgram K scheme=beforeBlocks K scheme b++block K scheme b++afterBlocks K scheme b := by
  interval_cases b <;>
    simp [productTileProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 9) :
    (beforeBlocks K scheme b).length=address K scheme b := by
  have hLengths : (List.range 9).map (fun i => (block K scheme i).length)=blockLengths K scheme := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 9) (hBlock : block K scheme b=call K scheme b next kernel) :
    productTileProgram K scheme=embedProgram (beforeBlocks K scheme b) kernel (afterBlocks K scheme b)
      (.copy 0 0 (address K scheme next)) := by
  rw [program_split K scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K scheme b hb]

theorem execute_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b < 9) (hBlock : block K scheme b=call K scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address K scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (productTileProgram K scheme) (ticks+1) s=some (callResult K scheme b next result) := by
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
  change (productTileProgram K scheme)[address K scheme b+result.pc]?=
    some (.copy 0 0 (address K scheme next)) at hAt
  have hStep : execute (productTileProgram K scheme) 1 (relocateState (address K scheme b) result)=
      some (callResult K scheme b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K scheme b hb] using hStep

theorem program_halted (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address K scheme 8) : Halted (productTileProgram K scheme) s := by
  rw [Halted,hpc,program_split K scheme 8 (by decide),←beforeBlocks_length K scheme 8 (by decide)]
  simp [block]

end NLAFFTClientPolynomialProductTileProgram
