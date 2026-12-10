module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductRateExecutionWork
public import SpectralRegularisation.Implementation.BrentKungCharacteristicUniformWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

/-- Ordinary counts25000/1, modulus degree25002, operand bases25003/4,
modulus25005, fresh arena25006. The second operand will later be supplied by
the executed Bezout frontend; it is an ordinary polynomial here. -/
def productAssignments : List Assignment := [
 .literal 7 0,.add 24000 25002 7,.add 24001 25000 7,.add 24002 25001 7,
 .add 24003 25003 7,.add 24004 25004 7,.add 24005 25005 7,.add 24006 25006 7]

def characteristicAssignments : List Assignment := [
 .literal 7 0,.add 12000 25002 7,.add 12001 16 7,.add 12002 25005 7,.add 12003 17 7]

def blockLengths (backend : UniformBackend) (radix : ℕ) : List ℕ := [
 (program productAssignments).length,(NLABrentKungRawModularProductProgram.rawProductProgram radix).length,
 (program characteristicAssignments).length,(NLABrentKungCharacteristicProgram.characteristicProgram backend radix).length,1]

def address (backend : UniformBackend) (radix b : ℕ) : ℕ := ((blockLengths backend radix).take b).sum

def call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address backend radix b) (.copy 0 0 (address backend radix next)))

def block (backend : UniformBackend) (radix : ℕ) : ℕ → Program
 | 0 => call backend radix 0 1 (program productAssignments)
 | 1 => call backend radix 1 2 (NLABrentKungRawModularProductProgram.rawProductProgram radix)
 | 2 => call backend radix 2 3 (program characteristicAssignments)
 | 3 => call backend radix 3 4 (NLABrentKungCharacteristicProgram.characteristicProgram backend radix)
 | _ => [.halt]

def representativeProgram (backend : UniformBackend) (radix : ℕ) : Program :=
 (List.range 5).flatMap (block backend radix)

def beforeBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
 ((List.range 5).take b).flatMap (block backend radix)

def afterBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
 ((List.range 5).drop (b+1)).flatMap (block backend radix)

def callResult (backend : UniformBackend) (radix b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address backend radix b) s) (address backend radix next)

def prepared (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult backend radix b next (run args {s with pc := 0})

theorem block_length (backend : UniformBackend) (k b : ℕ) (hb : b<5) :
 (block backend k b).length=(blockLengths backend k).getD b 0 := by
 interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (backend : UniformBackend) (k b : ℕ) (hb : b<5) :
 representativeProgram backend k=beforeBlocks backend k b++block backend k b++afterBlocks backend k b := by
 interval_cases b <;> simp [representativeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (k b : ℕ) (hb : b<5) :
 (beforeBlocks backend k b).length=address backend k b := by
 interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<5)
 (hBlock : block backend k b=call backend k b next kernel) :
 representativeProgram backend k=embedProgram (beforeBlocks backend k b) kernel (afterBlocks backend k b)
   (.copy 0 0 (address backend k next)) := by
 rw [root_split backend k b hb,hBlock]
 simp only [call,embedProgram,beforeBlocks_length backend k b hb]

theorem execute_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<5)
 (hBlock : block backend k b=call backend k b next kernel) (initial result : MachineState)
 (hpc : initial.pc=address backend k b) (steps : ℕ)
 (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
 execute (representativeProgram backend k) (steps+1) initial=some (callResult backend k b next result) := by
 let source : MachineState := {initial with pc := 0}
 have hStart : relocateState (beforeBlocks backend k b).length source=initial := by
   rw [beforeBlocks_length backend k b hb]
   change {initial with pc := address backend k b+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace := embedProgram_execute (beforeBlocks backend k b) kernel (afterBlocks backend k b)
   (.copy 0 0 (address backend k next)) steps source result he
 rw [←root_at_call backend k b next kernel hb hBlock,hStart] at hTrace
 have hFetch := embedProgram_halt_target (beforeBlocks backend k b) kernel (afterBlocks backend k b)
   (.copy 0 0 (address backend k next)) result hh
 rw [←root_at_call backend k b next kernel hb hBlock] at hFetch
 rw [execute_add,hTrace,Option.bind_some]
 simpa only [callResult,beforeBlocks_length backend k b hb] using
   NLAToomDFSController.copy_self_execute (representativeProgram backend k)
     (relocateState (beforeBlocks backend k b).length result) (address backend k next) hFetch

theorem root_halted (backend : UniformBackend) (radix : ℕ) (s : MachineState)
 (hpc : s.pc=address backend radix 4) : Halted (representativeProgram backend radix) s := by
 change (representativeProgram backend radix)[s.pc]?=some .halt
 rw [hpc,root_split backend radix 4 (by decide),←beforeBlocks_length backend radix 4 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks backend radix 4) (afterBlocks backend radix 4) .halt

end NLABrentKungRepresentativeProgram
