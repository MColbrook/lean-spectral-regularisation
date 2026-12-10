module

public import SpectralRegularisation.Implementation.PhaseRadialCircleRuntimeWork
public import SpectralRegularisation.Implementation.PhaseTwinEvaluationWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def evaluationAssignments : List Assignment := [
  .literal 40410 0,.add 40200 40400 40410,.add 40201 40401 40410,.add 40202 40402 40410,
  .add 40203 40404 40410,.add 40204 40405 40410,.add 40205 40406 40410,
  .add 40206 40101 40410,.add 40207 40403 40410]

def blockLengths (k : ℕ) : List ℕ := [1,
  (NLAPhaseRadialCircleProgram.radialCircleProgram k).length,5,10,
  (NLAPhaseTwinEvaluationProgram.twinProgram k).length,2]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def radialReturn (k : ℕ) : Instruction := .copy 0 0 (address k 2)

def twinReturn (k : ℕ) : Instruction := .mul 4 50 4 (address k 5)

def savePoint (k : ℕ) : Program := [
  .copy 46 4 (address k 2+1),.copy 47 5 (address k 2+2),
  .copy 41 46 (address k 2+3),.copy 42 47 (address k 2+4),.copy 43 50 (address k 3)]

def block (k : ℕ) : ℕ → Program
  | 0 => [.copy 50 43 (address k 1)]
  | 1 => (NLAPhaseRadialCircleProgram.radialCircleProgram k).map
      (relocateInstruction (address k 1) (radialReturn k))
  | 2 => savePoint k
  | 3 => (program evaluationAssignments).map (relocateInstruction (address k 3) (.copy 0 0 (address k 4)))
  | 4 => (NLAPhaseTwinEvaluationProgram.twinProgram k).map (relocateInstruction (address k 4) (twinReturn k))
  | 5 => [.mul 5 50 5 (address k 5+1),.halt]
  | _ => []

def phaseProgram (k : ℕ) : Program := (List.range 6).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 6).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block k)

def wholeClock (k K A N Q m M : ℕ) : ℕ :=
  NLAPhaseRadialCircleProgram.wholeClock k K A+
    NLAPhaseTwinEvaluationProgram.wholeClock k N Q m M+19

def wholeEnd (k K A N Q m M B : ℕ) : ℕ :=
  max (NLAPhaseRadialCircleProgram.wholeEnd k K A B)
    (NLAPhaseTwinEvaluationExecution.finalEnd k N Q m M
      (NLAPhaseWeightLayout.workspaceEnd k K A (B+2*K)))

theorem block_length (k b : ℕ) (hb : b<6) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,savePoint,NLANaturalIndexCode.program_length,evaluationAssignments]

theorem program_split (k b : ℕ) (hb : b<6) :
    phaseProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [phaseProgram,beforeBlocks,afterBlocks,List.range_succ,List.flatMap_append,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<6) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,blockLengths,List.range_succ,block,
    NLANaturalIndexCode.program_length,evaluationAssignments,savePoint] <;> omega

theorem program_length (k : ℕ) : (phaseProgram k).length=
    (NLAPhaseRadialCircleProgram.radialCircleProgram k).length+
      (NLAPhaseTwinEvaluationProgram.twinProgram k).length+18 := by
  simp [phaseProgram,List.range_succ,block,NLANaturalIndexCode.program_length,evaluationAssignments,savePoint]
  omega

theorem as_radial_embed (k : ℕ) : phaseProgram k=
    embedProgram (beforeBlocks k 1) (NLAPhaseRadialCircleProgram.radialCircleProgram k)
      (afterBlocks k 1) (radialReturn k) := by
  rw [program_split k 1 (by decide)]
  simp only [block,embedProgram,beforeBlocks_length k 1 (by decide)]

theorem as_twin_embed (k : ℕ) : phaseProgram k=
    embedProgram (beforeBlocks k 4) (NLAPhaseTwinEvaluationProgram.twinProgram k)
      (afterBlocks k 4) (twinReturn k) := by
  rw [program_split k 4 (by decide)]
  simp only [block,embedProgram,beforeBlocks_length k 4 (by decide)]

theorem as_evaluation_embed (k : ℕ) : phaseProgram k=
    embedProgram (beforeBlocks k 3) (program evaluationAssignments)
      (afterBlocks k 3) (.copy 0 0 (address k 4)) := by
  rw [program_split k 3 (by decide)]
  simp only [block,embedProgram,beforeBlocks_length k 3 (by decide)]

end NLAFastWeightedPhaseProgram
