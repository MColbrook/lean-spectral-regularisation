module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdPayloadWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeStartWork
public import SpectralRegularisation.Implementation.PolynomialFirstChildCallWork
public import SpectralRegularisation.Implementation.PolynomialSecondChildEntryWork
public import SpectralRegularisation.Implementation.PolynomialConstantTransformMachineWork
public import SpectralRegularisation.Implementation.PolynomialLiftAccumulateWork
public import SpectralRegularisation.Implementation.PolynomialEuclideanDivisionWork
public import SpectralRegularisation.Implementation.PolynomialEuclideanWeightWork
public import SpectralRegularisation.Implementation.PolynomialRemainderTrimWork

@[expose] public section

/-! One fixed recursive controller. Both recursive calls jump to the same
node entry. Child completion is a separate program point; it does not execute
the parent's return routine as part of the child segment. Global recursive
execution, semantic invariants and arena/stack bounds are separate proofs. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence)

def leafAssignments (constant : Bool) : List Assignment := [
  .literal 1550 0,.literal 1551 1,.literal 1552 8,
  .add 1400 1600 1601,.add 1608 1601 1550,.add 1609 1551 1550,
  .add 1601 1601 1552,.add 1511 (if constant then 1550 else 1510) 1550,
  .literal 1516 (if constant then 1 else 0)]

def leafScalars (constant : Bool) : Program :=
  if constant then [
    .copy 20 34 1,.copy 21 35 2,.copy 22 38 3,.copy 23 39 4,
    .copy 36 38 5,.copy 37 39 6,.halt]
  else [.copy 36 34 1,.copy 37 35 2,.halt]

def leafProgram (constant : Bool) : Program := sequence (program (leafAssignments constant))
  (sequence (leafScalars constant) (if constant then NLAPolynomialConstantTransformMachine.constantProgram
    else NLAPolynomialTransformScalarWriter.identityProgram))

def firstParityAssignments : List Assignment := [.literal 1550 0,.add 1516 1621 1550]

def blockLengths (k : ℕ) : List ℕ := [
  NLAPolynomialHalfGcdNodeStart.startProgram.length,4,
  (leafProgram false).length,(leafProgram true).length,
  NLAPolynomialFirstChildCall.callProgram.length,2,
  (NLAPolynomialFirstReturn.returnProgram k).length,2,
  (NLAPolynomialLiftAccumulate.mappedProgram false).length,
  (program firstParityAssignments).length,NLAPolynomialHalfGcdBranch.branchProgram.length,1,
  (NLAPolynomialEuclideanDivision.euclideanProgram k).length,
  NLAPolynomialEuclideanWeight.weightProgram.length,NLAPolynomialRemainderTrim.trimProgram.length,
  (NLAPolynomialEuclideanMatrix.matrixProgram k).length,
  (NLAPolynomialLiftAccumulate.mappedProgram true).length,NLAPolynomialHalfGcdBranch.branchProgram.length,
  NLAPolynomialSecondChildEntry.entryProgram.length,(NLAPolynomialMatrixJoin.joinProgram k).length,
  NLAPolynomialHalfGcdPayload.parityProgram.length,NLAPolynomialHalfGcdPayload.publishProgram.length,1]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 NLAPolynomialHalfGcdNodeStart.startProgram
  | 1 => [
      .indexLiteral 1550 0 (address k 1+1),.indexLiteral 1551 2 (address k 1+2),
      .indexBranchLT 1550 1501 (address k 1+3) (address k 2),
      .indexBranchLT 1500 1551 (address k 3) (address k 4)]
  | 2 => call k 2 21 (leafProgram false)
  | 3 => call k 3 21 (leafProgram true)
  | 4 => call k 4 0 NLAPolynomialFirstChildCall.callProgram
  | 5 => [.indexLiteral 1550 0 (address k 5+1),.indexBranchLT 1550 1590 (address k 6) (address k 22)]
  | 6 => call k 6 7 (NLAPolynomialFirstReturn.returnProgram k)
  | 7 => [.indexLiteral 1551 2 (address k 7+1),.indexBranchLT 1506 1551 (address k 8) (address k 16)]
  | 8 => call k 8 9 (NLAPolynomialLiftAccumulate.mappedProgram false)
  | 9 => call k 9 10 (program firstParityAssignments)
  | 10 => call k 10 11 NLAPolynomialHalfGcdBranch.branchProgram
  | 11 => [.indexBranchLT 1550 1521 (address k 12) (address k 21)]
  | 12 => call k 12 13 (NLAPolynomialEuclideanDivision.euclideanProgram k)
  | 13 => call k 13 14 NLAPolynomialEuclideanWeight.weightProgram
  | 14 => call k 14 15 NLAPolynomialRemainderTrim.trimProgram
  | 15 => call k 15 18 (NLAPolynomialEuclideanMatrix.matrixProgram k)
  | 16 => call k 16 17 (NLAPolynomialLiftAccumulate.mappedProgram true)
  | 17 => call k 17 19 NLAPolynomialHalfGcdBranch.branchProgram
  | 18 => call k 18 0 NLAPolynomialSecondChildEntry.entryProgram
  | 19 => call k 19 20 (NLAPolynomialMatrixJoin.joinProgram k)
  | 20 => call k 20 21 NLAPolynomialHalfGcdPayload.parityProgram
  | 21 => call k 21 5 NLAPolynomialHalfGcdPayload.publishProgram
  | _ => [.halt]

def rootProgram (k : ℕ) : Program := (List.range 23).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 23).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 23).drop (b+1)).flatMap (block k)

theorem leafProgram_length (constant : Bool) :
    (leafProgram constant).length = if constant then 180 else 41 := by
  cases constant <;>
    simp [leafProgram,leafAssignments,leafScalars,NLAPolynomialFirstReturn.sequence_length,program_length,
      NLAPolynomialConstantTransformMachine.constantProgram_length,NLAPolynomialTransformScalarWriter.identityProgram_length]

theorem block_length (k b : ℕ) (hb : b < 23) :
    (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (k b : ℕ) (hb : b < 23) :
    rootProgram k = beforeBlocks k b ++ block k b ++ afterBlocks k b := by
  have hr : b < (List.range 23).length := by simpa using hb
  have h := congrArg (List.flatMap (block k)) (List.take_append_drop b (List.range 23)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [rootProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (k b : ℕ) (hb : b ≤ 23) :
    (beforeBlocks k b).length = address k b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 23 := by omega
    have hr : b < (List.range 23).length := by simpa using hb'
    have hl : b < (blockLengths k).length := by simpa [blockLengths] using hb'
    have prev := ih (by omega)
    have len := block_length k b hb'
    simp only [beforeBlocks,List.take_succ_eq_append_getElem hr,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.getElem_range]
    change (beforeBlocks k b).length+(block k b).length = address k (b+1)
    rw [prev,len]
    change ((blockLengths k).take b).sum+(blockLengths k).getD b 0 =
      ((blockLengths k).take (b+1)).sum
    rw [List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getD_eq_getElem (blockLengths k) 0 hl]

theorem block_instruction (k b j : ℕ) (hb : b < 23) (hj : j < (block k b).length) :
    (rootProgram k)[address k b+j]? = (block k b)[j]? := by
  rw [root_split k b hb]
  have h := NLAPolynomialRowProductMachine.getElem_middle
    (beforeBlocks k b) (block k b) (afterBlocks k b) j hj
  simpa only [beforeBlocks_length k b (by omega)] using h

theorem root_as_call (k b next : ℕ) (kernel : Program) (hb : b < 23)
    (hBlock : block k b = call k b next kernel) :
    rootProgram k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b (by omega)]

def callResult (k b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address k b) result with pc := address k next}

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 23)
    (hBlock : block k b = call k b next kernel) (s result : MachineState)
    (hpc : s.pc = address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (rootProgram k) (ticks+1) s = some (callResult k b next result) := by
  have hs : relocateState (beforeBlocks k b).length {s with pc := 0} = s := by
    rw [beforeBlocks_length k b (by omega)]
    change {s with pc := address k b+0} = s
    rw [Nat.add_zero,←hpc]
  have hExec := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks {s with pc := 0} result he
  rw [hs,←root_as_call k b next kernel hb hBlock] at hExec
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←root_as_call k b next kernel hb hBlock,beforeBlocks_length k b (by omega)] at hFetch
  rw [beforeBlocks_length k b (by omega)] at hExec
  have jump : execute (rootProgram k) 1 (relocateState (address k b) result) =
      some (callResult k b next result) := by
    simp [execute,step,hFetch,callResult]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

def guarded (k : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update (Function.update s.indices 1550 0) 1551 2
  {s with pc := if s.indices 1501 = 0 then address k 2
    else if s.indices 1500 < 2 then address k 3 else address k 4,indices := ix}

theorem initial_guard_execute (k : ℕ) (s : MachineState) (hpc : s.pc = address k 1) :
    ∃ ticks, execute (rootProgram k) ticks s = some (guarded k s) ∧ ticks ≤ 4 := by
  have h0 := block_instruction k 1 0 (by decide) (by simp [block])
  have h1 := block_instruction k 1 1 (by decide) (by simp [block])
  have h2 := block_instruction k 1 2 (by decide) (by simp [block])
  have h3 := block_instruction k 1 3 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.add_zero] at h0 h1 h2 h3
  by_cases hm : s.indices 1501 = 0
  · refine ⟨3,?_,by omega⟩
    simp [execute,step,hpc,h0,h1,h2,guarded,hm]
  · have hp : 0 < s.indices 1501 := Nat.pos_of_ne_zero hm
    refine ⟨4,?_,by omega⟩
    simp [execute,step,hpc,h0,h1,h2,h3,guarded,hm,hp]

theorem completed_execute (k : ℕ) (s : MachineState) (hpc : s.pc = address k 5) :
    execute (rootProgram k) 2 s = some
      {s with pc := (if 0 < s.indices 1590 then address k 6 else address k 22),indices := Function.update s.indices 1550 0} := by
  have h0 := block_instruction k 5 0 (by decide) (by simp [block])
  have h1 := block_instruction k 5 1 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.add_zero] at h0 h1
  simp [execute,step,hpc,h0,h1]

theorem stage_execute (k : ℕ) (s : MachineState) (hpc : s.pc = address k 7) :
    execute (rootProgram k) 2 s = some
      {s with pc := (if s.indices 1506 < 2 then address k 8 else address k 16),indices := Function.update s.indices 1551 2} := by
  have h0 := block_instruction k 7 0 (by decide) (by simp [block])
  have h1 := block_instruction k 7 1 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.add_zero] at h0 h1
  simp [execute,step,hpc,h0,h1]

theorem first_stop_execute (k : ℕ) (s : MachineState) (hpc : s.pc = address k 11)
    (hZero : s.indices 1550 = 0) :
    execute (rootProgram k) 1 s = some
      {s with pc := if 0 < s.indices 1521 then address k 12 else address k 21} := by
  have h := block_instruction k 11 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hZero]

theorem root_halted (k : ℕ) (s : MachineState) (hpc : s.pc = address k 22) :
    Halted (rootProgram k) s := by
  have h := block_instruction k 22 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

end NLAPolynomialHalfGcdProgram
end
