module

/- Attributed source port of BatchedNodeInterpolationProgramWork; original pinned source SHA256 835317033dc9750e69742402f07943325065f836a65d24d924c63d36e7f90cc2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationExecutionWork

@[expose] public section

/-! Fixed row-major arbitrary-node interpolation loop. The placed-call
and counted-loop skeleton is reused from RowReverse29 with zero repeated
proof credit. K is fixed before every runtime table dimension. -/
noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 34599 0,.literal 34598 1,.literal 34597 2,
    .add 34500 0 34599,.add 34501 1 34599,.add 34502 15 34599,
    .add 34503 16 34599,.add 34504 17 34599,.add 34505 18 34599,
    .literal 34506 0,.add 34507 16 34599,.add 34508 17 34599,.mul 34509 34501 34597]

def rowAssignments : List Assignment :=
  [.add 0 34501 34599,.add 15 34502 34599,.add 16 34507 34599,
    .add 17 34508 34599,.add 18 34505 34599]

def advanceAssignments : List Assignment :=
  [.add 34507 34507 34509,.add 34508 34508 34509]

def returnAssignments : List Assignment :=
  [.add 0 34500 34599,.add 1 34501 34599,.add 15 34504 34599,.add 16 34508 34599]

def blockLengths (K : ℕ) : List ℕ :=
  [(program setupAssignments).length,1,(program rowAssignments).length,
    (NLAFFTClientBatchedNodeInterpolationExecution.rowProgram K).length,(program advanceAssignments).length,1,
      (program returnAssignments).length,1]

def address (K b : ℕ) : ℕ:=((blockLengths K).take b).sum
def call (K b next : ℕ) (kernel : Program) : Program:=
  kernel.map (relocateInstruction (address K b) (.copy 0 0 (address K next)))

def block (K : ℕ) : ℕ → Program
  | 0 => call K 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 34506 34500 (address K 2) (address K 6)]
  | 2 => call K 2 3 (program rowAssignments)
  | 3 => call K 3 4 (NLAFFTClientBatchedNodeInterpolationExecution.rowProgram K)
  | 4 => call K 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 34506 34506 34598 (address K 1)]
  | 6 => call K 6 7 (program returnAssignments)
  | _ => [.halt]

def batchProgram (K : ℕ) : Program:=(List.range 8).flatMap (block K)
def beforeBlocks (K b : ℕ) : Program:=((List.range 8).take b).flatMap (block K)
def afterBlocks (K b : ℕ) : Program:=((List.range 8).drop (b+1)).flatMap (block K)
def callResult (K b next : ℕ) (s : MachineState) : MachineState:=
  {relocateState (address K b) s with pc:=address K next}

theorem block_length (K b : ℕ) (hb : b<8) : (block K b).length=(blockLengths K).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (K b : ℕ) (hb : b<8) :
    batchProgram K=beforeBlocks K b++block K b++afterBlocks K b := by
  interval_cases b <;> simp [batchProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (K b : ℕ) (hb : b<8) : (beforeBlocks K b).length=address K b := by
  have hLengths : (List.range 8).map (fun i=>(block K i).length)=blockLengths K := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

theorem program_at_call (K b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block K b=call K b next kernel) :
    batchProgram K=embedProgram (beforeBlocks K b) kernel (afterBlocks K b) (.copy 0 0 (address K next)) := by
  rw [program_split K b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length K b hb]

theorem execute_call (K b next : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block K b=call K b next kernel) (s result : MachineState)
    (hpc : s.pc=address K b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (batchProgram K) (ticks+1) s=some (callResult K b next result) := by
  let source : MachineState:={s with pc:=0}
  have hStart : relocateState (beforeBlocks K b).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length K b hb,Nat.add_zero]
  have hEmbed:=embedProgram_execute (beforeBlocks K b) kernel (afterBlocks K b)
    (.copy 0 0 (address K next)) ticks source result he
  rw [hStart,←program_at_call K b next kernel hb hBlock] at hEmbed
  have hAt:=embedProgram_halt_target (beforeBlocks K b) kernel (afterBlocks K b)
    (.copy 0 0 (address K next)) result hh
  rw [←program_at_call K b next kernel hb hBlock,beforeBlocks_length K b hb] at hAt
  change (batchProgram K)[address K b+result.pc]?=some (.copy 0 0 (address K next)) at hAt
  have hStep : execute (batchProgram K) 1 (relocateState (address K b) result)=some (callResult K b next result) := by
    simp [execute,step,hAt,callResult,relocateState]
  rw [execute_add,hEmbed,Option.bind_some]
  simpa only [beforeBlocks_length K b hb] using hStep

theorem program_halted (K : ℕ) (s : MachineState) (hpc : s.pc=address K 7) : Halted (batchProgram K) s := by
  rw [Halted,hpc,program_split K 7 (by decide),←beforeBlocks_length K 7 (by decide)]
  simp [block]

theorem guard_instruction (K : ℕ) : (batchProgram K)[address K 1]?=
    some (.indexBranchLT 34506 34500 (address K 2) (address K 6)) := by
  rw [program_split K 1 (by decide),←beforeBlocks_length K 1 (by decide)]
  simp [block]

theorem bump_instruction (K : ℕ) : (batchProgram K)[address K 5]?=
    some (.indexAdd 34506 34506 34598 (address K 1)) := by
  rw [program_split K 5 (by decide),←beforeBlocks_length K 5 (by decide)]
  simp [block]

end NLAFFTClientBatchedNodeInterpolationProgram
