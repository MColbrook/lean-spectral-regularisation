module

public import SpectralRegularisation.Implementation.BrentKungPowerTableSetupWork
public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork

@[expose] public section

/-! Binary modular powering with two genuine modular products in each round.
The only quotient is computed by the fixed ordinary subtraction loop. Three
fixed coefficient buffers are updated by charged ordinary copies; no address is decoded. -/
noncomputable section
namespace NLABrentKungModularPowerProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs22000=e,22001=exponent,22002=p,22003=M,22004=arena. -/
def initialAssignments (radix : ℕ) : List Assignment := [
 .literal 7 0,.literal 22010 1,.literal 22011 2,
 .mul 22012 22000 22011,.add 22013 22004 7,
 .add 22014 22013 22012,.add 22015 22014 22012,
 .add 22016 22015 22012,.add 22017 22001 7,
 .literal 22023 (335*radix+52),.mul 22018 22000 22023,
 .add 22018 22016 22018,.add 22021 22004 22010,
 .add 0 22012 7,.add 15 22002 7,.add 16 22014 7]
def zeroAssignments : List Assignment := [
 .literal 7 0,.add 0 22012 7,.add 16 22013 7]
def oneAssignments : List Assignment := [.literal 7 0,.add 15 22013 7]
def quotientAssignments : List Assignment := [.literal 7 0,.add 64 22017 7]
def candidateAssignments : List Assignment := [
 .literal 7 0,.add 22019 66 7,.add 22020 69 7,
 .add 2500 22000 7,.add 2501 22013 7,.add 2502 22014 7,
 .add 2503 22003 7,.add 2504 22015 7,.add 2505 22016 7]
def accumulatorAssignments : List Assignment := [
 .literal 7 0,.add 0 22012 7,.add 15 22015 7,.add 16 22013 7]
def squareAssignments : List Assignment := [
 .literal 7 0,.add 2500 22000 7,.add 2501 22014 7,.add 2502 22014 7,
 .add 2503 22003 7,.add 2504 22015 7,.add 2505 22016 7]
def baseAssignments : List Assignment := [
 .literal 7 0,.add 0 22012 7,.add 15 22015 7,.add 16 22014 7]
def advanceAssignments : List Assignment := [.literal 7 0,.add 22017 22019 7]
def returnAssignments : List Assignment := [
 .literal 7 0,.add 0 22000 7,.add 16 22004 7,.add 17 22018 7]

def blockLengths (radix : ℕ) : List ℕ := [
 (program (initialAssignments radix)).length,copyWordsProgram.length,
 (program zeroAssignments).length,NLAZeroWordArray.zeroProgram.length,
 (program oneAssignments).length,NLABrentKungPowerTableProgram.oneProgram.length,
 1,(program quotientAssignments).length,(NLAFixedNaturalQuotient.quotientProgram 2).length,
 (program candidateAssignments).length,
 (NLABrentKungModularProductProgram.modularProductProgram radix).length,1,
 (program accumulatorAssignments).length,copyWordsProgram.length,
 (program squareAssignments).length,
 (NLABrentKungModularProductProgram.modularProductProgram radix).length,
 (program baseAssignments).length,copyWordsProgram.length,
 (program advanceAssignments).length,(program returnAssignments).length,1]
def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
 | 0 => call radix 0 1 (program (initialAssignments radix))
 | 1 => call radix 1 2 copyWordsProgram
 | 2 => call radix 2 3 (program zeroAssignments)
 | 3 => call radix 3 4 NLAZeroWordArray.zeroProgram
 | 4 => call radix 4 5 (program oneAssignments)
 | 5 => call radix 5 6 NLABrentKungPowerTableProgram.oneProgram
 | 6 => [.indexBranchLT 7 22017 (address radix 7) (address radix 19)]
 | 7 => call radix 7 8 (program quotientAssignments)
 | 8 => call radix 8 9 (NLAFixedNaturalQuotient.quotientProgram 2)
 | 9 => call radix 9 10 (program candidateAssignments)
 | 10 => call radix 10 11 (NLABrentKungModularProductProgram.modularProductProgram radix)
 | 11 => [.indexBranchLT 22020 22010 (address radix 14) (address radix 12)]
 | 12 => call radix 12 13 (program accumulatorAssignments)
 | 13 => call radix 13 14 copyWordsProgram
 | 14 => call radix 14 15 (program squareAssignments)
 | 15 => call radix 15 16 (NLABrentKungModularProductProgram.modularProductProgram radix)
 | 16 => call radix 16 17 (program baseAssignments)
 | 17 => call radix 17 18 copyWordsProgram
 | 18 => call radix 18 6 (program advanceAssignments)
 | 19 => call radix 19 20 (program returnAssignments)
 | _ => [.halt]
def powerProgram (radix : ℕ) : Program := (List.range 21).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 21).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 21).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult radix b next (run args {s with pc := 0})
def branchState (radix r t yes no : ℕ) (s : MachineState) : MachineState :=
 {s with pc := if s.indices r < s.indices t then address radix yes else address radix no}

theorem block_length (radix b : ℕ) (hb : b < 21) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,NLABrentKungPowerTableProgram.oneProgram,NLAZeroWordArray.zeroProgram_length,NLAFixedNaturalQuotient.quotientProgram_length]

theorem root_split (radix b : ℕ) (hb : b < 21) :
    powerProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [powerProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 21) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b < 21)
    (hBlock : block radix b=call radix b next kernel) :
    powerProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 21)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (powerProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b hb]
    change {initial with pc := address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks source result he
  rw [←root_at_call radix b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←root_at_call radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length radix b hb] using
    NLAToomDFSController.copy_self_execute (powerProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem branch_execute (radix b r t yes no : ℕ) (hb : b < 21)
 (hBlock : block radix b=[.indexBranchLT r t (address radix yes) (address radix no)])
 (s : MachineState) (hpc : s.pc=address radix b) :
 execute (powerProgram radix) 1 s=some (branchState radix r t yes no s) := by
 have hFetch : (powerProgram radix)[address radix b]?=
     some (.indexBranchLT r t (address radix yes) (address radix no)) := by
   rw [root_split radix b hb,←beforeBlocks_length radix b hb,hBlock]
   simpa only [List.append_assoc,List.singleton_append] using
     instruction_at_prefix (beforeBlocks radix b) (afterBlocks radix b)
       (.indexBranchLT r t (address radix yes) (address radix no))
 simp [execute,step,hpc,hFetch,branchState]

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 20) :
 Halted (powerProgram radix) s := by
 change (powerProgram radix)[s.pc]?=some .halt
 rw [hpc,root_split radix 20 (by decide),←beforeBlocks_length radix 20 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks radix 20) (afterBlocks radix 20) .halt

end NLABrentKungModularPowerProgram
