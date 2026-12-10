module

/- Attributed source port of BatchedNodeEvaluationBatchProgramWork; original pinned source SHA256 829c5c241dac9fa1c7af80b03774523b0b67d2823ec17450c1c070d7255c693b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationExecutionWork

@[expose] public section

/-! Fixed row-major ordinary polynomial evaluation batch. The placed-call skeleton is reused from the earlier interpolation batch with zero repeated proof credit. Input coefficient count and output point count have separate actual strides. -/
noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 35699 0,.literal 35698 1,.literal 35697 2,
    .add 35600 0 35699,.add 35601 1 35699,.add 35610 2 35699,
    .add 35602 16 35699,.add 35603 15 35699,.add 35604 17 35699,.add 35605 18 35699,
    .literal 35606 0,.add 35607 15 35699,.add 35608 17 35699,
    .mul 35609 35601 35697,.mul 35611 35610 35697]

def rowAssignments : List Assignment :=
  [.add 0 35601 35699,.add 1 35610 35699,.add 15 35607 35699,.add 16 35602 35699,
    .add 17 35608 35699,.add 18 35605 35699]

def advanceAssignments : List Assignment :=
  [.add 35607 35607 35609,.add 35608 35608 35611]

def returnAssignments : List Assignment :=
  [.add 0 35600 35699,.add 1 35601 35699,.add 2 35610 35699,.add 15 35604 35699,.add 16 35608 35699]

def blockLengths (K : ℕ) : List ℕ :=
  [(program setupAssignments).length,1,(program rowAssignments).length,
    (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K).length,(program advanceAssignments).length,1,
      (program returnAssignments).length,1]

def address (K b : ℕ) : ℕ:=((blockLengths K).take b).sum
def call (K b next : ℕ) (kernel : Program) : Program:=
  kernel.map (relocateInstruction (address K b) (.copy 0 0 (address K next)))

def block (K : ℕ) : ℕ → Program
  | 0 => call K 0 1 (program setupAssignments)
  | 1 => [.indexBranchLT 35606 35600 (address K 2) (address K 6)]
  | 2 => call K 2 3 (program rowAssignments)
  | 3 => call K 3 4 (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K)
  | 4 => call K 4 5 (program advanceAssignments)
  | 5 => [.indexAdd 35606 35606 35698 (address K 1)]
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
    some (.indexBranchLT 35606 35600 (address K 2) (address K 6)) := by
  rw [program_split K 1 (by decide),←beforeBlocks_length K 1 (by decide)]
  simp [block]

theorem bump_instruction (K : ℕ) : (batchProgram K)[address K 5]?=
    some (.indexAdd 35606 35606 35698 (address K 1)) := by
  rw [program_split K 5 (by decide),←beforeBlocks_length K 5 (by decide)]
  simp [block]

end NLAFFTClientBatchedNodeEvaluationBatchProgram
