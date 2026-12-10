module

public import SpectralRegularisation.Implementation.UniformMatrixRootWork
public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed pointwise matrix-product controller. Input0 is matrix order,
1 point count,15/16 entry-major value tables and17 point-major output.
The temporary squares and arena are computed by charged index instructions.
No matrix-product table, pointwise execution trace or runtime code is input. -/
noncomputable section
namespace NLAPolynomialMatrixPointProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 9514 0,.add 9500 0 9514,.add 9501 1 9514,
  .add 9502 15 9514,.add 9503 16 9514,.add 9504 17 9514,
  .mul 9511 9500 9500,.literal 9512 1,.literal 9513 2,
  .mul 9515 9513 9511,.mul 9516 9515 9501,.mul 9517 9513 9501,
  .add 9518 9504 9516,.add 9505 9518 9517,.add 9506 9505 9515,
  .literal 9507 0,.add 9508 9502 9514,.add 9509 9503 9514,.add 9510 9504 9514]

def gatherAAssignments : List Assignment := [
  .add 0 9511 9514,.add 16 9508 9514,.add 17 9505 9514,.add 20 9501 9514]
def gatherBAssignments : List Assignment := [
  .add 0 9511 9514,.add 16 9509 9514,.add 17 9506 9514,.add 20 9501 9514]
def matrixAssignments : List Assignment := [
  .add 1004 9500 9514,.add 1005 9505 9514,.add 1006 9506 9514,.add 1007 9510 9514]
def advanceAssignments : List Assignment := [
  .add 9508 9508 9513,.add 9509 9509 9513,.add 9510 9510 9515]

def blockLengths {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List ℕ := [
  (NLANaturalIndexCode.program setupAssignments).length,1,
  (NLANaturalIndexCode.program gatherAAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (NLANaturalIndexCode.program gatherBAssignments).length,NLAToomStridedGather.gatherProgram.length,
  (NLANaturalIndexCode.program matrixAssignments).length,(NLAUniformMatrixRoot.rootProgram scheme).length,
  (NLANaturalIndexCode.program advanceAssignments).length,1]
def address {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  ((blockLengths scheme).take b).sum
def call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address scheme b) (.copy 0 0 (address scheme next)))
def block {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → Program
  | 0 => call scheme 0 1 (NLANaturalIndexCode.program setupAssignments)
  | 1 => [.indexBranchLT 9507 9501 (address scheme 2) (address scheme 9)]
  | 2 => call scheme 2 3 (NLANaturalIndexCode.program gatherAAssignments)
  | 3 => call scheme 3 4 NLAToomStridedGather.gatherProgram
  | 4 => call scheme 4 5 (NLANaturalIndexCode.program gatherBAssignments)
  | 5 => call scheme 5 6 NLAToomStridedGather.gatherProgram
  | 6 => call scheme 6 7 (NLANaturalIndexCode.program matrixAssignments)
  | 7 => call scheme 7 8 (NLAUniformMatrixRoot.rootProgram scheme)
  | 8 => (NLANaturalIndexCode.program advanceAssignments).map
      (relocateInstruction (address scheme 8) (.indexAdd 9507 9507 9512 (address scheme 1)))
  | _ => [.halt]
def pointProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 10).flatMap (block scheme)
def beforeBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 10).take b).flatMap (block scheme)
def afterBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 10).drop (b+1)).flatMap (block scheme)
def callResult {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (next : ℕ) (s : MachineState) : MachineState := {s with pc:=address scheme next}

theorem block_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<10) :
    (block scheme b).length=(blockLengths scheme).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<10) :
    pointProgram scheme=beforeBlocks scheme b++block scheme b++afterBlocks scheme b := by
  interval_cases b <;>
    simp [pointProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b<10) :
    (beforeBlocks scheme b).length=address scheme b := by
  interval_cases b <;>
    simp [beforeBlocks,address,blockLengths,block,call,List.range_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem program_at_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b<10) (hBlock : block scheme b=call scheme b next kernel) :
    pointProgram scheme=embedProgram (beforeBlocks scheme b) kernel (afterBlocks scheme b)
      (.copy 0 0 (address scheme next)) := by
  rw [program_split scheme b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length scheme b hb]

theorem execute_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (kernel : Program) (hb : b<10) (hBlock : block scheme b=call scheme b next kernel)
    (s result : MachineState) (hpc : s.pc=address scheme b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (pointProgram scheme) (ticks+1) s=some (callResult scheme next result) := by
  let source : MachineState := {s with pc:=0}
  have hStart : relocateState (beforeBlocks scheme b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length scheme b hb,Nat.add_zero]
  have hEmbed := embedProgram_execute (beforeBlocks scheme b) kernel (afterBlocks scheme b)
    (.copy 0 0 (address scheme next)) ticks source result he
  rw [hStart,←program_at_call scheme b next kernel hb hBlock] at hEmbed
  have hAt := embedProgram_halt_target (beforeBlocks scheme b) kernel (afterBlocks scheme b)
    (.copy 0 0 (address scheme next)) result hh
  rw [←program_at_call scheme b next kernel hb hBlock,beforeBlocks_length scheme b hb] at hAt
  change (pointProgram scheme)[address scheme b+result.pc]?=some (.copy 0 0 (address scheme next)) at hAt
  have hStep : execute (pointProgram scheme) 1 (relocateState (address scheme b) result)=
      some (callResult scheme next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length scheme b hb] using hStep

theorem guard_instruction {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (pointProgram scheme)[address scheme 1]?=
      some (.indexBranchLT 9507 9501 (address scheme 2) (address scheme 9)) := by
  rw [program_split scheme 1 (by decide),←beforeBlocks_length scheme 1 (by decide)]
  simp [block]

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address scheme 9) : Halted (pointProgram scheme) s := by
  rw [Halted,hpc,program_split scheme 9 (by decide),←beforeBlocks_length scheme 9 (by decide)]
  simp [block]

end NLAPolynomialMatrixPointProgram
