module

public import SpectralRegularisation.Implementation.BrentKungRawPowerRateExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Slots24000=e,24001/2=raw operand counts,24003/4=operand bases,
24005=monic-modulus base and24006=first fresh word. -/
def geometryAssignments (radix : ℕ) : List Assignment := [
 .literal 7 0,.literal 24100 1,.literal 24101 2,.literal 24102 4,
 .mul 24103 24000 24101,.add 24104 24006 24103,
 .mul 24105 24000 24102,.add 24105 24006 24105,
 .add 24106 24000 24100,.add 24107 24001 24002,.add 24107 24107 24106,
 .literal 24108 (134*radix+24),.mul 24109 24107 24108,.add 24109 24105 24109,
 .literal 24111 (335*radix+52),.mul 24110 24000 24111,.add 24110 24109 24110]

def leftAssignments : List Assignment := [
 .literal 7 0,.add 2300 24001 7,.add 2301 24106 7,.add 2302 24003 7,
 .add 2303 24005 7,.add 2304 24105 7,.add 2305 24000 7,.add 2306 24006 7]

def rightAssignments : List Assignment := [
 .literal 7 0,.add 2300 24002 7,.add 2301 24106 7,.add 2302 24004 7,
 .add 2303 24005 7,.add 2304 24105 7,.add 2305 24000 7,.add 2306 24104 7]

def productAssignments : List Assignment := [
 .literal 7 0,.add 2500 24000 7,.add 2501 24006 7,.add 2502 24104 7,
 .add 2503 24005 7,.add 2504 24006 7,.add 2505 24109 7]

def returnAssignments : List Assignment := [
 .literal 7 0,.add 0 24000 7,.add 16 24006 7,.add 17 24110 7]

def blockLengths (radix : ℕ) : List ℕ := [
 (program (geometryAssignments radix)).length,(program leftAssignments).length,
 (NLAPolynomialRemainderNodeProgram.nodeProgram radix).length,(program rightAssignments).length,
 (NLAPolynomialRemainderNodeProgram.nodeProgram radix).length,(program productAssignments).length,
 (NLABrentKungModularProductProgram.modularProductProgram radix).length,(program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
 | 0 => call radix 0 1 (program (geometryAssignments radix))
 | 1 => call radix 1 2 (program leftAssignments)
 | 2 => call radix 2 3 (NLAPolynomialRemainderNodeProgram.nodeProgram radix)
 | 3 => call radix 3 4 (program rightAssignments)
 | 4 => call radix 4 5 (NLAPolynomialRemainderNodeProgram.nodeProgram radix)
 | 5 => call radix 5 6 (program productAssignments)
 | 6 => call radix 6 7 (NLABrentKungModularProductProgram.modularProductProgram radix)
 | 7 => call radix 7 8 (program returnAssignments)
 | _ => [.halt]

def rawProductProgram (radix : ℕ) : Program := (List.range 9).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program := ((List.range 9).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult radix b next (run args {s with pc := 0})

theorem block_length (k b : ℕ) (hb : b < 9) :
 (block k b).length=(blockLengths k).getD b 0 := by
 interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (k b : ℕ) (hb : b < 9) :
 rawProductProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
 interval_cases b <;> simp [rawProductProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 9) :
 (beforeBlocks k b).length=address k b := by
 interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 9)
 (hBlock : block k b=call k b next kernel) :
 rawProductProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
   (.copy 0 0 (address k next)) := by
 rw [root_split k b hb,hBlock]
 simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 9)
 (hBlock : block k b=call k b next kernel) (initial result : MachineState)
 (hpc : initial.pc=address k b) (steps : ℕ)
 (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
 execute (rawProductProgram k) (steps+1) initial=some (callResult k b next result) := by
 let source : MachineState := {initial with pc := 0}
 have hStart : relocateState (beforeBlocks k b).length source=initial := by
   rw [beforeBlocks_length k b hb]
   change {initial with pc := address k b+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
   (.copy 0 0 (address k next)) steps source result he
 rw [←root_at_call k b next kernel hb hBlock,hStart] at hTrace
 have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
   (.copy 0 0 (address k next)) result hh
 rw [←root_at_call k b next kernel hb hBlock] at hFetch
 rw [execute_add,hTrace,Option.bind_some]
 simpa only [callResult,beforeBlocks_length k b hb] using
   NLAToomDFSController.copy_self_execute (rawProductProgram k)
     (relocateState (beforeBlocks k b).length result) (address k next) hFetch

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 8) :
 Halted (rawProductProgram radix) s := by
 change (rawProductProgram radix)[s.pc]?=some .halt
 rw [hpc,root_split radix 8 (by decide),←beforeBlocks_length radix 8 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks radix 8) (afterBlocks radix 8) .halt

end NLABrentKungRawModularProductProgram
