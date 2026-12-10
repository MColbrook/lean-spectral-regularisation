module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationRuntimeWork
public import SpectralRegularisation.Implementation.PolynomialDerivativeProgramWork

@[expose] public section

/-! A raw-modulus Laurent row: compute its formal reciprocal and derivative,
then run the checked local row code. No prepared derivative or inverse input. -/

noncomputable section
namespace NLABrentKungRawLaurentRowProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs3000=e,3001=q address,3002=M address,3003=output,3004=workspace. -/
def initialAssignments : List Assignment := [
  .literal 7 0,.add 2800 3000 7,.add 2801 3002 7,.add 2802 3004 7]

def derivativeAssignments : List Assignment := [
  .literal 7 0,.literal 3025 1,
  .add 3020 0 7,.add 3021 16 7,.add 3022 17 7,
  .add 3023 3000 3000,.add 3024 3022 3023,
  .add 0 3000 3025,.add 15 3002 7,.add 16 3022 7]

def rowAssignments : List Assignment := [
  .literal 7 0,.add 2900 3000 7,.add 2901 3001 7,.add 2902 3002 7,
  .add 2903 3022 7,.add 2904 3021 7,.add 2905 3020 7,
  .add 2906 3003 7,.add 2907 3024 7]

def blockLengths (radix : ℕ) : List ℕ := [
  (program initialAssignments).length,
  (NLABrentKungLaurentPreparationProgram.preparationProgram radix).length,
  (program derivativeAssignments).length,NLAPolynomialDerivativeMachine.derivativeProgram.length,
  (program rowAssignments).length,(NLABrentKungLaurentRowProgram.rowProgram radix).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program initialAssignments)
  | 1 => call radix 1 2 (NLABrentKungLaurentPreparationProgram.preparationProgram radix)
  | 2 => call radix 2 3 (program derivativeAssignments)
  | 3 => call radix 3 4 NLAPolynomialDerivativeMachine.derivativeProgram
  | 4 => call radix 4 5 (program rowAssignments)
  | 5 => call radix 5 6 (NLABrentKungLaurentRowProgram.rowProgram radix)
  | _ => [.halt]

def rawRowProgram (radix : ℕ) : Program := (List.range 7).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 7).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})

def derivativeBase (radix e B : ℕ) : ℕ :=
  NLABrentKungLaurentPreparationProgram.workspaceEnd radix e B

def localWorkspace (radix e B : ℕ) : ℕ := derivativeBase radix e B+2*e

def workspaceEnd (radix e B : ℕ) : ℕ :=
  NLABrentKungLaurentRowProgram.workspaceEnd radix e
    (NLABrentKungLaurentPreparationProgram.capacity e) (localWorkspace radix e B)

def rawRowClock (radix e : ℕ) : ℕ :=
  NLABrentKungLaurentPreparationProgram.preparationClock radix e+
  NLABrentKungLaurentRowProgram.rowClock radix e
    (NLABrentKungLaurentPreparationProgram.capacity e)+13*e+40

theorem block_length (radix b : ℕ) (hb : b<7) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<7) :
    rawRowProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [rawRowProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<7) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block radix b=call radix b next kernel) :
    rawRowProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rawRowProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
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
    NLAToomDFSController.copy_self_execute (rawRowProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 6) :
    Halted (rawRowProgram radix) s := by
  change (rawRowProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 6 (by decide),←beforeBlocks_length radix 6 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 6) (afterBlocks radix 6) .halt

end NLABrentKungRawLaurentRowProgram
