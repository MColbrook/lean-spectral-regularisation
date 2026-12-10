module

public import SpectralRegularisation.Implementation.ComplexIntegerPowerWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! One fixed program builds every descending Vandermonde entry from its
ordinary input node word using the previously checked binary complex-power
kernel. There is no input power table or future-state oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeProgram
open DeterministicSpectralRegularisation

def setup : Program := [
  .indexLiteral 98190 0 1,.indexLiteral 98191 1 2,
  .indexLiteral 98192 2 3,.indexLiteral 98100 0 4,.halt]

def rowSetup : Program := [
  .indexLiteral 98101 0 1,.indexSub 1120 98000 98191 2,
  .indexSub 1120 1120 98100 3,.halt]

def entrySetup : Program := [
  .indexMul 98102 98192 98101 1,.indexAdd 98102 98001 98102 2,
  .indexAdd 98103 98102 98191 3,.read 5 98102 4,.read 7 98103 5,
  .indexMul 98104 98100 98000 6,.indexAdd 98104 98104 98101 7,
  .indexMul 98104 98104 98192 8,.indexAdd 98104 98002 98104 9,
  .indexAdd 98105 98104 98191 10,.halt]

def store : Program := [
  .write 98104 4 1,.write 98105 6 2,.indexAdd 98101 98101 98191 3,.halt]

def advance : Program := [.indexAdd 98100 98100 98191 1,.halt]

def blockLengths : List ℕ := [5,1,4,1,11,33,4,2,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 setup
  | 1 => [.indexBranchLT 98100 98000 (address 2) (address 8)]
  | 2 => call 2 3 rowSetup
  | 3 => [.indexBranchLT 98101 98000 (address 4) (address 7)]
  | 4 => call 4 5 entrySetup
  | 5 => call 5 6 NLAComplexIntegerPower.naturalPowerProgram
  | 6 => call 6 3 store
  | 7 => call 7 1 advance
  | _ => [.halt]

def vandermondeProgram : Program := (List.range 9).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 9).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap block

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address b) s with pc:=address next}

theorem program_length : vandermondeProgram.length=62 := rfl

theorem block_length (b : ℕ) (hb : b < 9) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call,setup,rowSetup,entrySetup,store,advance,NLAComplexIntegerPower.naturalPowerProgram_length]

theorem program_split (b : ℕ) (hb : b < 9) :
    vandermondeProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;>
    simp [vandermondeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 9) : (beforeBlocks b).length=address b := by
  have hl : (List.range 9).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths,setup,rowSetup,entrySetup,store,advance,NLAComplexIntegerPower.naturalPowerProgram_length]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 9)
    (hBlock : block b=call b next kernel) :
    vandermondeProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 9)
    (hBlock : block b=call b next kernel) (s result : MachineState)
    (hp : s.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute vandermondeProgram (ticks+1) s=some (callResult b next result) := by
  have hstart : relocateState (beforeBlocks b).length {s with pc:=0}=s := by
    change {s with pc:=(beforeBlocks b).length+0}=s
    rw [beforeBlocks_length b hb,Nat.add_zero,←hp]
  have hembed:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call b next kernel hb hBlock] at hembed
  have htarget:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock,beforeBlocks_length b hb] at htarget
  change vandermondeProgram[address b+result.pc]?=some (.copy 0 0 (address next)) at htarget
  have hjump : execute vandermondeProgram 1 (relocateState (address b) result)=
      some (callResult b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  have heAll:=NLAScalarTrialSelector.execute_trans vandermondeProgram _ _
    s (relocateState (address b) result) (callResult b next result)
    (by simpa only [beforeBlocks_length b hb] using hembed) hjump
  exact heAll

theorem program_halted (s : MachineState) (hp : s.pc=address 8) :
    Halted vandermondeProgram s := by
  rw [Halted,hp,program_split 8 (by decide),←beforeBlocks_length 8 (by decide)]
  simp [block]

theorem guard_execution (b left right yes no : ℕ) (hb : b < 9)
    (hBlock : block b=[.indexBranchLT left right yes no]) (s : MachineState)
    (hp : s.pc=address b) :
    execute vandermondeProgram 1 s=
      some {s with pc:=if s.indices left<s.indices right then yes else no} := by
  have hfetch : vandermondeProgram[s.pc]?=some (.indexBranchLT left right yes no) := by
    rw [hp,program_split b hb,←beforeBlocks_length b hb]
    simp [hBlock]
  simp [execute,step,hfetch]

end NLASeedDescendingVandermondeProgram
end
