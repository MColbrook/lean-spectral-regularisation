module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.PolynomialDerivativeProgramWork
public import SpectralRegularisation.Implementation.ToomPolynomialRowMachineWork

@[expose] public section

/-! Actual ordinary-array critical polynomial f'v-fv'. All derivatives,
zero padding, complex sign scaling, products, and addresses are executed. -/
noncomputable section
namespace NLABrentKungCriticalProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def geometryAssignments (radix : ℕ) : List Assignment := [
 .literal 7 0,.literal 8 1,.literal 9 2,
 .add 31100 31000 31001,.add 31100 31100 8,
 .mul 31110 9 31100,.add 31101 31004 31110,
 .add 31102 31101 31110,.add 31103 31102 31110,
 .add 31104 31103 31110,.add 31105 31104 31110,
 .add 31106 31105 31110,.literal 31111 (2*(4+67*radix)),
 .mul 31111 31111 31100,.add 31107 31106 31111,
 .add 0 31100 7,.add 1 31000 7,.add 16 31002 7,.add 17 31004 7]

def padVAssignments : List Assignment := [
 .literal 7 0,.add 0 31100 7,.add 1 31001 7,.add 16 31003 7,.add 17 31101 7]
def derivativeFAssignments : List Assignment := [
 .literal 7 0,.add 0 31100 7,.add 15 31004 7,.add 16 31102 7]
def derivativeVAssignments : List Assignment := [
 .literal 7 0,.add 0 31100 7,.add 15 31101 7,.add 16 31103 7]
def padDFAssignments : List Assignment := [
 .literal 7 0,.literal 8 1,.add 0 31100 7,.sub 1 31100 8,.add 16 31102 7,.add 17 31104 7]
def padDVAssignments : List Assignment := [
 .literal 7 0,.literal 8 1,.add 0 31100 7,.sub 1 31100 8,.add 16 31103 7,.add 17 31105 7]
def scaleAssignments : List Assignment := [
 .literal 7 0,.add 15 31105 7,.add 16 31100 7]
def scaleLiterals : Program := [.literal 8 (-1) 1,.literal 9 0 2,.halt]
def rowAssignments : List Assignment := [
 .literal 7 0,.add 1100 31100 7,.add 1101 31104 7,.add 1102 31004 7,
 .add 1103 31101 7,.add 1104 31105 7,.add 1105 31106 7]
def returnAssignments : List Assignment := [
 .literal 7 0,.literal 8 1,.literal 9 2,.mul 0 9 31100,.sub 0 0 8,
 .add 16 31106 7,.add 17 31107 7]

def capacity (NF NV : ℕ) : ℕ := NF+NV+1
def vBase (NF NV B : ℕ) : ℕ := B+2*capacity NF NV
def dFBase (NF NV B : ℕ) : ℕ := B+4*capacity NF NV
def dVBase (NF NV B : ℕ) : ℕ := B+6*capacity NF NV
def paddedDFBase (NF NV B : ℕ) : ℕ := B+8*capacity NF NV
def paddedDVBase (NF NV B : ℕ) : ℕ := B+10*capacity NF NV
def outputBase (NF NV B : ℕ) : ℕ := B+12*capacity NF NV
def workspaceEnd (radix NF NV B : ℕ) : ℕ := outputBase NF NV B+2*(4+67*radix)*capacity NF NV

def blockLengths (radix : ℕ) : List ℕ := [
 (program (geometryAssignments radix)).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program padVAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program derivativeFAssignments).length,NLAPolynomialDerivativeMachine.derivativeProgram.length,
 (program derivativeVAssignments).length,NLAPolynomialDerivativeMachine.derivativeProgram.length,
 (program padDFAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program padDVAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program scaleAssignments).length,scaleLiterals.length,NLAComplexPolynomialScale.scaleProgram.length,
 (program rowAssignments).length,(NLAToomPolynomialRowMachine.concreteRowProgram radix).length,
 (program returnAssignments).length,1]
def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
 | 0 => call radix 0 1 (program (geometryAssignments radix))
 | 1 => call radix 1 2 NLAPolynomialPadCopy.padCopyProgram
 | 2 => call radix 2 3 (program padVAssignments)
 | 3 => call radix 3 4 NLAPolynomialPadCopy.padCopyProgram
 | 4 => call radix 4 5 (program derivativeFAssignments)
 | 5 => call radix 5 6 NLAPolynomialDerivativeMachine.derivativeProgram
 | 6 => call radix 6 7 (program derivativeVAssignments)
 | 7 => call radix 7 8 NLAPolynomialDerivativeMachine.derivativeProgram
 | 8 => call radix 8 9 (program padDFAssignments)
 | 9 => call radix 9 10 NLAPolynomialPadCopy.padCopyProgram
 | 10 => call radix 10 11 (program padDVAssignments)
 | 11 => call radix 11 12 NLAPolynomialPadCopy.padCopyProgram
 | 12 => call radix 12 13 (program scaleAssignments)
 | 13 => call radix 13 14 scaleLiterals
 | 14 => call radix 14 15 NLAComplexPolynomialScale.scaleProgram
 | 15 => call radix 15 16 (program rowAssignments)
 | 16 => call radix 16 17 (NLAToomPolynomialRowMachine.concreteRowProgram radix)
 | 17 => call radix 17 18 (program returnAssignments)
 | _ => [.halt]
def criticalProgram (radix : ℕ) : Program := (List.range 19).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 19).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 19).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult radix b next (run args {s with pc:=0})
def criticalClock (radix NF NV : ℕ) : ℕ :=
 2*NLAToomRootExecution.rootClock radix (capacity NF NV)+164*capacity NF NV+256

theorem block_length (radix b : ℕ) (hb : b<19) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<19) :
    criticalProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [criticalProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<19) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b<19)
    (hBlock : block radix b=call radix b next kernel) :
    criticalProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<19)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (criticalProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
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
    NLAToomDFSController.copy_self_execute (criticalProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 18) :
    Halted (criticalProgram radix) s := by
  change (criticalProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 18 (by decide),←beforeBlocks_length radix 18 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 18) (afterBlocks radix 18) .halt

end NLABrentKungCriticalProgram
