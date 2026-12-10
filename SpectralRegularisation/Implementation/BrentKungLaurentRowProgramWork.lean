module

public import SpectralRegularisation.Implementation.BrentKungModularProductCallerWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationCallerWork
public import SpectralRegularisation.Implementation.BrentKungLaurentPrefixWork

@[expose] public section

/-! One fixed Laurent-row controller. It computes (M' q)%M, reverses it,
pads the actual words, multiplies by the common computed reciprocal and crops
the first e coefficients. Input/output promises and the execution proof live
in the accompanying call/refinement modules. -/

noncomputable section
namespace NLABrentKungLaurentRowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs2900=e,2901=q,2902=M,2903=M',2904=inverse,2905=P,
2906=row output and2907=workspace. P is the preceding actual preparation result. -/
def initialAssignments (radix : ℕ) : List Assignment := [
  .literal 7 0,.literal 2920 2,.literal 2921 4,.literal 2922 (335*radix+52),
  .mul 2923 2900 2920,.add 2924 2907 2923,
  .mul 2925 2900 2922,.add 2925 2924 2925,.add 2926 2925 2923,
  .mul 2928 2905 2920,.add 2927 2926 2928,.mul 2929 2905 2921,
  .add 2930 2927 2929,.literal 2931 (67*radix),.mul 2932 2905 2931,.add 2940 2930 2932,
  .add 2500 2900 7,.add 2501 2903 7,.add 2502 2901 7,
  .add 2503 2902 7,.add 2504 2907 7,.add 2505 2924 7]

def reverseAssignments : List Assignment := [
  .literal 7 0,.add 0 2900 7,.add 15 2907 7,.add 16 2925 7]

def padAssignments : List Assignment := [
  .literal 7 0,.add 0 2905 7,.add 1 2900 7,.add 16 2925 7,.add 17 2926 7]

def productAssignments : List Assignment := [
  .literal 7 0,.add 0 2905 7,.add 1 2905 7,.add 15 2926 7,
  .add 16 2904 7,.add 17 2927 7,.add 18 2930 7]

def cropAssignments : List Assignment := [
  .literal 7 0,.add 0 2900 7,.add 1 2900 7,.add 16 2927 7,.add 17 2906 7]

def returnAssignments : List Assignment := [
  .literal 7 0,.add 0 2900 7,.add 16 2906 7,.add 17 2940 7]

def blockLengths (radix : ℕ) : List ℕ := [
  (program (initialAssignments radix)).length,
  (NLABrentKungModularProductProgram.modularProductProgram radix).length,
  (program reverseAssignments).length,NLAPolynomialReverseMachine.reverseProgram.length,
  (program padAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program productAssignments).length,(NLAToomRootProgram.rootProgram radix).length,
  (program cropAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))
def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (program (initialAssignments radix))
  | 1 => call radix 1 (NLABrentKungModularProductProgram.modularProductProgram radix)
  | 2 => call radix 2 (program reverseAssignments)
  | 3 => call radix 3 NLAPolynomialReverseMachine.reverseProgram
  | 4 => call radix 4 (program padAssignments)
  | 5 => call radix 5 NLAPolynomialPadCopy.padCopyProgram
  | 6 => call radix 6 (program productAssignments)
  | 7 => call radix 7 (NLAToomRootProgram.rootProgram radix)
  | 8 => call radix 8 (program cropAssignments)
  | 9 => call radix 9 NLAPolynomialPadCopy.padCopyProgram
  | 10 => call radix 10 (program returnAssignments)
  | _ => [.halt]
def rowProgram (radix : ℕ) : Program := (List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (s : MachineState) : MachineState := {s with pc := address radix (b+1)}
def prepared (radix b : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  returned radix b (run args {s with pc := 0})

def modularWorkspace (e B : ℕ) : ℕ := B+2*e
def reversedBase (radix e B : ℕ) : ℕ :=
  NLABrentKungModularProductProgram.workspaceEnd radix e (modularWorkspace e B)
def paddedBase (radix e B : ℕ) : ℕ := reversedBase radix e B+2*e
def productBase (radix e P B : ℕ) : ℕ := paddedBase radix e B+2*P
def workspaceEnd (radix e P B : ℕ) : ℕ := productBase radix e P B+4*P+NLAToomRootExecution.scratchWords radix P
def rowClock (radix e P : ℕ) : ℕ :=
  NLABrentKungModularProductProgram.productClock radix e+NLAToomRootExecution.rootClock radix P+
    30*e+19*P+124

theorem block_length (radix b : ℕ) (hb : b<12) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<12) :
    rowProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [rowProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<12) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block radix b=call radix b kernel) :
    rowProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [root_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rowProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc := address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) ticks source result he
  rw [←root_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) result hh
  rw [←root_at_call radix b kernel hb hBlock] at hFetch
  change (rowProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (rowProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 11) :
    Halted (rowProgram radix) s := by
  change (rowProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 11 (by decide),←beforeBlocks_length radix 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 11) (afterBlocks radix 11) .halt

end NLABrentKungLaurentRowProgram
