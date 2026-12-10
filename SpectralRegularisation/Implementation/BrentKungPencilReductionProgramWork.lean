module

public import SpectralRegularisation.Implementation.BrentKungCriticalRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork
public import SpectralRegularisation.Implementation.ToomPolynomialDivisionMachineWork

@[expose] public section

/-! The actual polynomial-pencil preprocessing path from original p/q words.
The same normalized GCD code computes h; two concrete divisions compute f/v;
the critical-polynomial program computes f'v-fv'. The q=0 case is included in
this preprocessing and will be selected by the later derived-degree branch. -/
noncomputable section
namespace NLABrentKungPencilReductionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Ordinary inputs33000=n,33001=p source,33002=q source,33003=fresh arena.
Both input arrays have n+1 words. No h/f/v/critical polynomial is supplied. -/
def gcdAssignments : List Assignment := [
 .literal 7 0,.literal 8 1,.add 33120 33000 8,
 .add 2000 33120 7,.add 2001 33120 7,.add 2002 33001 7,
 .add 2003 33002 7,.add 2004 33003 7]

def numeratorAssignments : List Assignment := [
 .literal 7 0,.add 33100 0 7,.add 33101 15 7,.add 33109 1 7,.add 33110 18 7,
 .add 1041 33120 7,.add 1045 33100 7,.add 1040 33001 7,.add 1044 33101 7,.add 1047 33110 7]

def denominatorAssignments (power : ℕ) : List Assignment := [
 .literal 7 0,.literal 8 2,.literal 9 (10+67*(2^power)),
 .add 33102 1024 7,.mul 33103 8 1024,.add 33103 1026 33103,
 .mul 33111 9 1024,.add 33111 1026 33111,
 .add 1041 33120 7,.add 1045 33100 7,.add 1040 33002 7,.add 1044 33101 7,.add 1047 33111 7]

def criticalAssignments (power : ℕ) : List Assignment := [
 .literal 7 0,.literal 8 2,.literal 9 (10+67*(2^power)),
 .add 33104 1024 7,.mul 33105 8 1024,.add 33105 1026 33105,
 .mul 33112 9 1024,.add 33112 1026 33112,
 .add 31000 33102 7,.add 31001 33104 7,.add 31002 33103 7,.add 31003 33105 7,.add 31004 33112 7]

def returnAssignments : List Assignment := [
 .literal 7 0,.add 33106 0 7,.add 33107 16 7,.add 33108 17 7]

def blockLengths (power : ℕ) : List ℕ := [
 (program gcdAssignments).length,(NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).length,
 (program numeratorAssignments).length,(NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power))).length,
 (program (denominatorAssignments power)).length,(NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power))).length,
 (program (criticalAssignments power)).length,(NLABrentKungCriticalProgram.criticalProgram (2^power)).length,
 (program returnAssignments).length,1]

def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum
def call (power b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))
def block (power : ℕ) : ℕ → Program
 | 0 => call power 0 1 (program gcdAssignments)
 | 1 => call power 1 2 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
 | 2 => call power 2 3 (program numeratorAssignments)
 | 3 => call power 3 4 (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power)))
 | 4 => call power 4 5 (program (denominatorAssignments power))
 | 5 => call power 5 6 (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power)))
 | 6 => call power 6 7 (program (criticalAssignments power))
 | 7 => call power 7 8 (NLABrentKungCriticalProgram.criticalProgram (2^power))
 | 8 => call power 8 9 (program returnAssignments)
 | _ => [.halt]
def reductionProgram (power : ℕ) : Program := (List.range 10).flatMap (block power)
def beforeBlocks (power b : ℕ) : Program := ((List.range 10).take b).flatMap (block power)
def afterBlocks (power b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block power)
def callResult (power b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address power b) s) (address power next)
def prepared (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult power b next (run args {s with pc:=0})

theorem block_length (power b : ℕ) (hb : b<10) :
    (block power b).length=(blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (power b : ℕ) (hb : b<10) :
    reductionProgram power=beforeBlocks power b++block power b++afterBlocks power b := by
  interval_cases b <;> simp [reductionProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (power b : ℕ) (hb : b<10) :
    (beforeBlocks power b).length=address power b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (power b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block power b=call power b next kernel) :
    reductionProgram power=embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b hb]

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block power b=call power b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address power b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (reductionProgram power) (ticks+1) initial=some (callResult power b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks power b).length source=initial := by
    rw [beforeBlocks_length power b hb]
    change {initial with pc := address power b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) ticks source result he
  rw [←root_at_call power b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) result hh
  rw [←root_at_call power b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length power b hb] using
    NLAToomDFSController.copy_self_execute (reductionProgram power)
      (relocateState (beforeBlocks power b).length result) (address power next) hFetch

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 9) :
    Halted (reductionProgram power) s := by
  change (reductionProgram power)[s.pc]?=some .halt
  rw [hpc,root_split power 9 (by decide),←beforeBlocks_length power 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks power 9) (afterBlocks power 9) .halt

end NLABrentKungPencilReductionProgram
