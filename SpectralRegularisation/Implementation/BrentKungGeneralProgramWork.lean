module

public import SpectralRegularisation.Implementation.BrentKungScalarOutputWork
public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeUniformWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

/-- Ordinary original W/v/f counts and bases30000..30006; no intermediate
modulus, inverse, zero-test result or successful trace is supplied. -/
def commonAssignments : List Assignment := [
 .literal 7 0,.add 29000 30000 7,.add 29001 30001 7,.add 29002 30002 7,
 .add 29003 30003 7,.add 29004 30004 7,.add 29005 30005 7,.add 29006 30006 7]

def zeroAssignments : List Assignment := [.literal 7 0,.literal 29300 0,.add 16 17 7]
def oneAssignments : List Assignment := [.literal 7 0,.literal 29300 1,.add 16 17 7]

def inverseAssignments : List Assignment := [
 .literal 7 0,.add 26000 30002 7,.add 26001 30001 7,.add 26002 1 7,
 .add 26003 30005 7,.add 26004 30004 7,.add 26005 16 7,.add 26006 17 7]

def blockLengths (backend : UniformBackend) (power : ℕ) : List ℕ := [
 (program commonAssignments).length,(NLABrentKungRawCommonZeroProgram.rawCommonZeroProgram power).length,
 3,(program zeroAssignments).length,(program oneAssignments).length,
 NLABrentKungScalarOutput.scalarProgram.length,(program inverseAssignments).length,
 (NLABrentKungInverseRepresentativeProgram.inverseRepresentativeProgram backend power).length,1]

def address (backend : UniformBackend) (power b : ℕ) : ℕ := ((blockLengths backend power).take b).sum

def call (backend : UniformBackend) (power b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address backend power b) (.copy 0 0 (address backend power next)))

def dispatchProgram (backend : UniformBackend) (power : ℕ) : Program := [
 .indexLiteral 7 0 (address backend power 2+1),
 .indexBranchLT 7 19 (address backend power 3) (address backend power 2+2),
 .indexBranchLT 7 1 (address backend power 6) (address backend power 4)]

def block (backend : UniformBackend) (power : ℕ) : ℕ → Program
 | 0 => call backend power 0 1 (program commonAssignments)
 | 1 => call backend power 1 2 (NLABrentKungRawCommonZeroProgram.rawCommonZeroProgram power)
 | 2 => dispatchProgram backend power
 | 3 => call backend power 3 5 (program zeroAssignments)
 | 4 => call backend power 4 5 (program oneAssignments)
 | 5 => call backend power 5 8 NLABrentKungScalarOutput.scalarProgram
 | 6 => call backend power 6 7 (program inverseAssignments)
 | 7 => call backend power 7 8 (NLABrentKungInverseRepresentativeProgram.inverseRepresentativeProgram backend power)
 | _ => [.halt]

def generalProgram (backend : UniformBackend) (power : ℕ) : Program :=
 (List.range 9).flatMap (block backend power)

def beforeBlocks (backend : UniformBackend) (power b : ℕ) : Program :=
 ((List.range 9).take b).flatMap (block backend power)

def afterBlocks (backend : UniformBackend) (power b : ℕ) : Program :=
 ((List.range 9).drop (b+1)).flatMap (block backend power)

def callResult (backend : UniformBackend) (power b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address backend power b) s) (address backend power next)

def prepared (backend : UniformBackend) (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult backend power b next (run args {s with pc := 0})

theorem block_length (backend : UniformBackend) (k b : ℕ) (hb : b<9) :
 (block backend k b).length=(blockLengths backend k).getD b 0 := by
 interval_cases b <;> simp [block,call,blockLengths,program_length,dispatchProgram,NLABrentKungScalarOutput.scalarProgram]

theorem root_split (backend : UniformBackend) (k b : ℕ) (hb : b<9) :
 generalProgram backend k=beforeBlocks backend k b++block backend k b++afterBlocks backend k b := by
 interval_cases b <;> simp [generalProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (k b : ℕ) (hb : b<9) :
 (beforeBlocks backend k b).length=address backend k b := by
 interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<9)
 (hBlock : block backend k b=call backend k b next kernel) :
 generalProgram backend k=embedProgram (beforeBlocks backend k b) kernel (afterBlocks backend k b)
   (.copy 0 0 (address backend k next)) := by
 rw [root_split backend k b hb,hBlock]
 simp only [call,embedProgram,beforeBlocks_length backend k b hb]

theorem execute_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<9)
 (hBlock : block backend k b=call backend k b next kernel) (initial result : MachineState)
 (hpc : initial.pc=address backend k b) (steps : ℕ)
 (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
 execute (generalProgram backend k) (steps+1) initial=some (callResult backend k b next result) := by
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
   NLAToomDFSController.copy_self_execute (generalProgram backend k)
     (relocateState (beforeBlocks backend k b).length result) (address backend k next) hFetch

theorem root_halted (backend : UniformBackend) (radix : ℕ) (s : MachineState)
 (hpc : s.pc=address backend radix 8) : Halted (generalProgram backend radix) s := by
 change (generalProgram backend radix)[s.pc]?=some .halt
 rw [hpc,root_split backend radix 8 (by decide),←beforeBlocks_length backend radix 8 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks backend radix 8) (afterBlocks backend radix 8) .halt

end NLABrentKungGeneralProgram

end
