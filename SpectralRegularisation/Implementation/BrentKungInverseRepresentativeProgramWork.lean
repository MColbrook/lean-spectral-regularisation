module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeUniformWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdInverseResultWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

/-- Ordinary inputs26000/1=counts,26002=positive modulus degree,
26003/4=raw numerator/denominator,26005=monic modulus,26006=fresh arena.
The denominator is reduced by an actual node call before ordinary GCD.
No modular inverse table is supplied. -/
def reductionAssignments (power : ℕ) : List Assignment := [
 .literal 7 0,.literal 26100 1,.literal 26101 2,
 .add 26102 26002 26100,.mul 26103 26002 26101,.add 26103 26006 26103,
 .add 26104 26001 26102,.literal 26105 (134*(2^power)+24),
 .mul 26104 26104 26105,.add 26104 26103 26104,
 .add 2300 26001 7,.add 2301 26102 7,.add 2302 26004 7,
 .add 2303 26005 7,.add 2304 26103 7,.add 2305 26002 7,.add 2306 26006 7]

def gcdAssignments : List Assignment := [
 .literal 7 0,.add 2000 26102 7,.add 2001 26002 7,
 .add 2002 26005 7,.add 2003 26006 7,.add 2004 26104 7]

def representativeAssignments : List Assignment := [
 .literal 7 0,.add 25000 26000 7,.add 25001 17 7,.add 25002 26002 7,
 .add 25003 26003 7,.add 25004 19 7,.add 25005 26005 7,.add 25006 18 7]

def blockLengths (backend : UniformBackend) (power : ℕ) : List ℕ := [
 (program (reductionAssignments power)).length,
 (NLAPolynomialRemainderNodeProgram.nodeProgram (2^power)).length,
 (program gcdAssignments).length,(NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).length,
 (program representativeAssignments).length,
 (NLABrentKungRepresentativeProgram.representativeProgram backend (2^power)).length,1]

def address (backend : UniformBackend) (power b : ℕ) : ℕ := ((blockLengths backend power).take b).sum

def call (backend : UniformBackend) (power b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address backend power b) (.copy 0 0 (address backend power next)))

def block (backend : UniformBackend) (power : ℕ) : ℕ → Program
 | 0 => call backend power 0 1 (program (reductionAssignments power))
 | 1 => call backend power 1 2 (NLAPolynomialRemainderNodeProgram.nodeProgram (2^power))
 | 2 => call backend power 2 3 (program gcdAssignments)
 | 3 => call backend power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
 | 4 => call backend power 4 5 (program representativeAssignments)
 | 5 => call backend power 5 6 (NLABrentKungRepresentativeProgram.representativeProgram backend (2^power))
 | _ => [.halt]

def inverseRepresentativeProgram (backend : UniformBackend) (power : ℕ) : Program :=
 (List.range 7).flatMap (block backend power)

def beforeBlocks (backend : UniformBackend) (power b : ℕ) : Program :=
 ((List.range 7).take b).flatMap (block backend power)

def afterBlocks (backend : UniformBackend) (power b : ℕ) : Program :=
 ((List.range 7).drop (b+1)).flatMap (block backend power)

def callResult (backend : UniformBackend) (power b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address backend power b) s) (address backend power next)

def prepared (backend : UniformBackend) (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult backend power b next (run args {s with pc := 0})

theorem block_length (backend : UniformBackend) (k b : ℕ) (hb : b<7) :
 (block backend k b).length=(blockLengths backend k).getD b 0 := by
 interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (backend : UniformBackend) (k b : ℕ) (hb : b<7) :
 inverseRepresentativeProgram backend k=beforeBlocks backend k b++block backend k b++afterBlocks backend k b := by
 interval_cases b <;> simp [inverseRepresentativeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (k b : ℕ) (hb : b<7) :
 (beforeBlocks backend k b).length=address backend k b := by
 interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<7)
 (hBlock : block backend k b=call backend k b next kernel) :
 inverseRepresentativeProgram backend k=embedProgram (beforeBlocks backend k b) kernel (afterBlocks backend k b)
   (.copy 0 0 (address backend k next)) := by
 rw [root_split backend k b hb,hBlock]
 simp only [call,embedProgram,beforeBlocks_length backend k b hb]

theorem execute_call (backend : UniformBackend) (k b next : ℕ) (kernel : Program) (hb : b<7)
 (hBlock : block backend k b=call backend k b next kernel) (initial result : MachineState)
 (hpc : initial.pc=address backend k b) (steps : ℕ)
 (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
 execute (inverseRepresentativeProgram backend k) (steps+1) initial=some (callResult backend k b next result) := by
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
   NLAToomDFSController.copy_self_execute (inverseRepresentativeProgram backend k)
     (relocateState (beforeBlocks backend k b).length result) (address backend k next) hFetch

theorem root_halted (backend : UniformBackend) (radix : ℕ) (s : MachineState)
 (hpc : s.pc=address backend radix 6) : Halted (inverseRepresentativeProgram backend radix) s := by
 change (inverseRepresentativeProgram backend radix)[s.pc]?=some .halt
 rw [hpc,root_split backend radix 6 (by decide),←beforeBlocks_length backend radix 6 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks backend radix 6) (afterBlocks backend radix 6) .halt

end NLABrentKungInverseRepresentativeProgram

end
