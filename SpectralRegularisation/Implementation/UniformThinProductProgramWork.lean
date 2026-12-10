module

public import SpectralRegularisation.Implementation.ThinTileProductWork
public import SpectralRegularisation.Implementation.NaturalTileCoverWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAThinTileInputs

/-! One fixed12-block controller for ordinary U(n×w)*V(w×n).
The w=0 branch writes the zero output directly. The positive-width branch
computes its covering multiple N and all buffer addresses, zeros an N×N
output, gathers and multiplies each pair of w×w tiles, scatters via ordinary
AXPY, and crops n×n. Full execution/semantic/runtime assembly is separate.
The extra2N-word gap before tileA makes the existing AXPY kernel's conservative
strided-row separation contract hold even on the last block row/column. -/

def zeroArguments : List Assignment := [
  .mul 0 1600 1600,.literal 1620 2,.mul 0 0 1620,.add 16 1604 1617]

def allocationArguments : List Assignment := [
  .literal 1059 0,.literal 1620 2,.mul 1621 1600 1601,.mul 1621 1621 1620,
  .add 1056 1602 1621,.add 1057 1603 1621,.mul 1621 1600 1600,
  .mul 1621 1621 1620,.add 1058 1604 1621]

def layoutArguments : List Assignment := [
  .add 1605 1056 1617,.mul 1620 1610 1610,.literal 1621 2,.mul 1620 1620 1621,
  .mul 1622 1610 1621,.add 1607 1605 1620,.add 1607 1607 1622,
  .mul 1623 1601 1601,.mul 1623 1623 1621,.add 1608 1607 1623,.add 1609 1608 1623,
  .add 0 1620 1617,.add 16 1605 1617]

def loopArguments : List Assignment := [.literal 1613 0,.literal 1614 0]

def scatterArguments : List Assignment := [
  .add 0 1601 1617,.add 20 1610 1617,.add 16 1609 1617,
  .mul 1620 1613 1601,.mul 1620 1620 1610,.mul 1621 1614 1601,
  .add 1620 1620 1621,.literal 1621 2,.mul 1620 1620 1621,.add 17 1605 1620]

def cropArguments : List Assignment := [
  .add 0 1600 1617,.add 20 1610 1617,.add 16 1605 1617,.add 17 1604 1617]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → List Program
  | 1 => [program zeroArguments,NLAMemoryZero.zeroProgram]
  | 2 => [program allocationArguments,NLAMatrixRootSetup.maximumProgram 1057,
      NLAMatrixRootSetup.maximumProgram 1058,NLANaturalTileCover.coverProgram,
      program layoutArguments,NLAMemoryZero.zeroProgram,program loopArguments]
  | 4 => [program [.literal 1614 0]]
  | 6 => [tilePairProgram scheme]
  | 7 => [program scatterArguments,[.literal 8 1 1,.halt],NLARealWeightedBlockAxpy.blockAxpyProgram]
  | 8 => [program [.add 1614 1614 1612]]
  | 9 => [program [.add 1613 1613 1612]]
  | 10 => [program cropArguments,NLAMatrixBlockGather.blockGatherProgram]
  | _ => []

def nextBlock : ℕ → ℕ
  | 1 => 11 | 2 => 3 | 4 => 5 | 6 => 7 | 7 => 8 | 8 => 5 | 9 => 3 | 10 => 11 | _ => 11

def blockSize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  if b = 0 then 2 else if b = 3 ∨ b = 5 ∨ b = 11 then 1 else programSize (sources scheme b)

def address {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  (((List.range 12).map (blockSize scheme)).take b).sum

def block {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  if b = 0 then [.indexLiteral 1617 0 1,.indexBranchLT 1617 1601 (address scheme 2) (address scheme 1)]
  else if b = 3 then [.indexBranchLT 1613 1611 (address scheme 4) (address scheme 10)]
  else if b = 5 then [.indexBranchLT 1614 1611 (address scheme 6) (address scheme 9)]
  else if b = 11 then [.halt]
  else chainCode (sources scheme b) (address scheme b) (address scheme (nextBlock b))

def thinProductProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 12).flatMap (block scheme)

def beforeBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 12).take b).flatMap (block scheme)

def afterBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 12).drop (b+1)).flatMap (block scheme)

theorem block_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) :
    (block scheme b).length = blockSize scheme b := by
  by_cases h0 : b = 0
  · simp [block,blockSize,h0]
  · by_cases h3 : b = 3
    · simp [block,blockSize,h0,h3]
    · by_cases h5 : b = 5
      · simp [block,blockSize,h0,h3,h5]
      · by_cases h11 : b = 11
        · simp [block,blockSize,h0,h3,h5,h11]
        · simp [block,blockSize,h0,h3,h5,h11,chainCode_length,programSize]

theorem program_split {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 12) :
    thinProductProgram scheme = beforeBlocks scheme b++block scheme b++afterBlocks scheme b := by
  interval_cases b <;> simp [thinProductProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 12) :
    (beforeBlocks scheme b).length = address scheme b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length]

theorem execute_sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b ticks : ℕ)
    (hb : b < 12) (h0 : b ≠ 0) (h3 : b ≠ 3) (h5 : b ≠ 5) (h11 : b ≠ 11)
    (hNonempty : sources scheme b ≠ []) (initial final : MachineState)
    (hpc : initial.pc = address scheme b) (hTrace : ChainExecution (sources scheme b) initial ticks final) :
    execute (thinProductProgram scheme) ticks initial = some {final with pc := address scheme (nextBlock b)} := by
  have he := chainExecution_compile hTrace (beforeBlocks scheme b) (afterBlocks scheme b) (address scheme (nextBlock b))
  rw [beforeBlocks_length scheme b hb] at he
  have hBlock : block scheme b = chainCode (sources scheme b) (address scheme b) (address scheme (nextBlock b)) := by
    simp [block,h0,h3,h5,h11]
  rw [←hBlock,←program_split scheme b hb] at he
  have hStart : {initial with pc := address scheme b} = initial := by rw [←hpc]
  simpa only [hStart,ite_eq_right hNonempty] using he

end NLAUniformThinProductProgram
