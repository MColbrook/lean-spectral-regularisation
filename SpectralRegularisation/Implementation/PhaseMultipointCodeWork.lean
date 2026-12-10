module

public import SpectralRegularisation.Implementation.PhaseMultipointMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointCode
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseMultipointProgram

def beforeBlocks (k b : ℕ) : Program := ((List.range 9).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap (block k)
def callResult (k next : ℕ) (s : MachineState) : MachineState := {s with pc:=address k next}

theorem block_length (k b : ℕ) (hb : b<9) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,selectionCode,program_length,
    setupAssignments_length,gridAssignments_length,multipointAssignments_length,argmaxAssignments_length,
    NLACayleyGridMachine.gridProgram_length,NLAComplexArgmax.argmaxProgram_length]

theorem program_split (k b : ℕ) (hb : b<9) :
    phaseProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [phaseProgram,beforeBlocks,afterBlocks,List.range_succ,List.flatMap_append,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<9) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,blockLengths,List.range_succ,block,call,
    selectionCode,program_length,setupAssignments_length,gridAssignments_length,
    multipointAssignments_length,argmaxAssignments_length,NLACayleyGridMachine.gridProgram_length,
    NLAComplexArgmax.argmaxProgram_length] <;> omega

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block k b=call k b next kernel) :
    phaseProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<9)
    (hBlock : block k b=call k b next kernel)
    (s result : MachineState) (hp : s.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (phaseProgram k) (ticks+1) s=some (callResult k next result) := by
  have hstart : relocateState (beforeBlocks k b).length {s with pc:=0}=s := by
    cases s;simp_all only [relocateState,beforeBlocks_length k b hb,Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call k b next kernel hb hBlock] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←program_at_call k b next kernel hb hBlock] at hs
  change (phaseProgram k)[(beforeBlocks k b).length+result.pc]?=some (.copy 0 0 (address k next)) at hs
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,callResult,relocateState]

theorem as_selection (k : ℕ) : phaseProgram k=beforeBlocks k 8++selectionCode k := by
  rw [program_split k 8 (by decide)]
  simp [block,afterBlocks,List.range_succ]

theorem program_halted (k : ℕ) (s : MachineState) (hp : s.pc=address k 8+6) :
    Halted (phaseProgram k) s := by
  let before:=beforeBlocks k 8++(selectionCode k).take 6
  have hlen : before.length=address k 8+6 := by simp [before,beforeBlocks_length k 8 (by decide),selectionCode]
  have hsplit : phaseProgram k=before++[.halt] := by rw [as_selection];simp [before,selectionCode,List.append_assoc]
  unfold Halted
  rw [hp,←hlen,hsplit]
  exact instruction_at_prefix before [] .halt

end NLAPhaseMultipointCode
