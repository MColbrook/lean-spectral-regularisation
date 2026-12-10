module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Counts and pointers refer to ordinary f and monic D. A later saturation
composition derives the D table and its degree from the original W/v input. -/
def reductionAssignments (power : ℕ) : List Assignment := [
  .literal 7 0,.literal 28100 1,.literal 28101 2,
  .add 28102 28002 28100,.mul 28103 28002 28101,.add 28103 28004 28103,
  .add 28104 28000 28102,.literal 28105 (134*(2^power)+24),
  .mul 28104 28104 28105,.add 28104 28103 28104,
  .add 2300 28000 7,.add 2301 28102 7,.add 2302 28001 7,
  .add 2303 28003 7,.add 2304 28103 7,.add 2305 28002 7,.add 2306 28004 7]

def gcdAssignments : List Assignment := [
  .literal 7 0,.add 2000 28102 7,.add 2001 28002 7,
  .add 2002 28003 7,.add 2003 28004 7,.add 2004 28104 7]

/-- A genuine branch on the returned GCD coefficient count. -/
def flagProgram : Program := [
  .indexLiteral 28191 1 1,.indexBranchLT 28191 0 3 2,
  .indexLiteral 28090 0 4,.indexLiteral 28090 1 4,.halt]

def flagResult (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=(Function.update (Function.update s.indices 28191 1) 28090 (if 1<s.indices 0 then 1 else 0))}

def blockLengths (power : ℕ) : List ℕ := [
  (program (reductionAssignments power)).length,
  (NLAPolynomialRemainderNodeProgram.nodeProgram (2^power)).length,
  (program gcdAssignments).length,(NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).length,5,1]

def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum

def call (power b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))

def block (power : ℕ) : ℕ → Program
  | 0 => call power 0 1 (program (reductionAssignments power))
  | 1 => call power 1 2 (NLAPolynomialRemainderNodeProgram.nodeProgram (2^power))
  | 2 => call power 2 3 (program gcdAssignments)
  | 3 => call power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
  | 4 => call power 4 5 flagProgram
  | _ => [.halt]

def commonZeroProgram (power : ℕ) : Program := (List.range 6).flatMap (block power)

def beforeBlocks (power b : ℕ) : Program := ((List.range 6).take b).flatMap (block power)

def afterBlocks (power b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block power)

def callResult (power b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address power b) s) (address power next)

def prepared (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult power b next (run args {s with pc:=0})

theorem block_length (power b : ℕ) (hb : b<6) :
    (block power b).length=(blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,flagProgram]

theorem root_split (power b : ℕ) (hb : b<6) :
    commonZeroProgram power=beforeBlocks power b++block power b++afterBlocks power b := by
  interval_cases b <;> simp [commonZeroProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (power b : ℕ) (hb : b<6) :
    (beforeBlocks power b).length=address power b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (power b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block power b=call power b next kernel) :
    commonZeroProgram power=embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b hb]

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block power b=call power b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address power b) (steps : ℕ)
    (he : execute kernel steps {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (commonZeroProgram power) (steps+1) initial=some (callResult power b next result) := by
  let source : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks power b).length source=initial := by
    rw [beforeBlocks_length power b hb]
    change {initial with pc:=address power b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) steps source result he
  rw [←root_at_call power b next kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) result hh
  rw [←root_at_call power b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length power b hb] using
    NLAToomDFSController.copy_self_execute (commonZeroProgram power)
      (relocateState (beforeBlocks power b).length result) (address power next) hFetch

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 5) :
    Halted (commonZeroProgram power) s := by
  change (commonZeroProgram power)[s.pc]?=some .halt
  rw [hpc,root_split power 5 (by decide),←beforeBlocks_length power 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks power 5) (afterBlocks power 5) .halt

end NLABrentKungCommonZeroProgram
end
