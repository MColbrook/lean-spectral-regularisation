module

public import SpectralRegularisation.Implementation.PhaseWeightLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightCode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram

def beforeBlocks (k b : ℕ) : Program := ((List.range 9).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap (block k)
def callResult (k next : ℕ) (s : MachineState) : MachineState := {s with pc:=address k next}

theorem block_length (k b : ℕ) (hb : b<9) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,front_length,NLADyadicWeightBudget.weightPreprocessProgram_length,
    layoutAssignments_length,NLAPolynomialPadCopy.padCopyProgram_length,taylorPadAssignments_length,
    productAssignments_length,returnAssignments_length]

theorem program_split (k b : ℕ) (hb : b<9) :
    weightProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [weightProgram,beforeBlocks,afterBlocks,List.range_succ,List.flatMap_append,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<9) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,blockLengths,List.range_succ,block,call,
    program_length,front_length,NLADyadicWeightBudget.weightPreprocessProgram_length,
    layoutAssignments_length,NLAPolynomialPadCopy.padCopyProgram_length,taylorPadAssignments_length,
    productAssignments_length,returnAssignments_length] <;> omega

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block k b=call k b next kernel) :
    weightProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block k b=call k b next kernel)
    (s result : MachineState) (hp : s.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (weightProgram k) (ticks+1) s=some (callResult k next result) := by
  have hstart : relocateState (beforeBlocks k b).length {s with pc:=0}=s := by
    cases s;simp_all only [relocateState,beforeBlocks_length k b hb,Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call k b next kernel hb hBlock] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←program_at_call k b next kernel hb hBlock] at hs
  change (weightProgram k)[(beforeBlocks k b).length+result.pc]?=some (.copy 0 0 (address k next)) at hs
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,callResult,relocateState]

theorem as_return (k : ℕ) : weightProgram k=beforeBlocks k 8++
    (program returnAssignments).map (relocateInstruction (address k 8) .halt) := by
  rw [program_split k 8 (by decide)]
  simp [block,afterBlocks,List.range_succ]

theorem program_halted (k : ℕ) (s : MachineState) (hp : s.pc=address k 8+4) :
    Halted (weightProgram k) s := by
  have hs:=as_return k
  unfold Halted
  rw [hp,hs,List.getElem?_append_right (by rw [beforeBlocks_length k 8 (by decide)];omega),
    beforeBlocks_length k 8 (by decide),Nat.add_sub_cancel_left]
  simp [program,returnAssignments,code,instruction,relocateInstruction]

end NLAPhaseWeightCode
