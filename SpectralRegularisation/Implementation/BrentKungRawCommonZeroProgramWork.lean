module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroCallerWork
public import SpectralRegularisation.Implementation.BrentKungRawSaturationRateResultWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Original W/v/f arrays and a fresh arena; all saturation and common-zero
metadata are computed from these ordinary inputs. -/
def saturationAssignments : List Assignment := [
  .literal 7 0,.add 27000 29000 7,.add 27001 29001 7,
  .add 27002 29003 7,.add 27003 29004 7,.add 27004 29006 7]

def commonAssignments : List Assignment := [
  .literal 7 0,.literal 29106 1,.add 29100 1 7,.add 29101 16 7,.add 29102 0 7,
  .add 29104 27105 7,.add 29105 27106 7,.add 29107 17 7,
  .add 28000 29002 7,.add 28001 29005 7,.sub 28002 27105 29106,
  .add 28003 27106 7,.add 28004 17 7]

def finishAssignments : List Assignment := [
  .literal 7 0,.add 0 29102 7,.add 1 29100 7,.add 16 29101 7,
  .add 17 18 7,.add 18 29006 7,.add 19 28090 7,
  .add 20 29104 7,.add 21 29105 7]

def blockLengths (power : ℕ) : List ℕ := [
  (program saturationAssignments).length,(NLABrentKungRawSaturationProgram.saturationProgram power).length,
  (program commonAssignments).length,(NLABrentKungCommonZeroProgram.commonZeroProgram power).length,
  (program finishAssignments).length,1]

def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum

def call (power b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))

def block (power : ℕ) : ℕ → Program
  | 0 => call power 0 1 (program saturationAssignments)
  | 1 => call power 1 2 (NLABrentKungRawSaturationProgram.saturationProgram power)
  | 2 => call power 2 3 (program commonAssignments)
  | 3 => call power 3 4 (NLABrentKungCommonZeroProgram.commonZeroProgram power)
  | 4 => call power 4 5 (program finishAssignments)
  | _ => [.halt]

def rawCommonZeroProgram (power : ℕ) : Program := (List.range 6).flatMap (block power)

def beforeBlocks (power b : ℕ) : Program := ((List.range 6).take b).flatMap (block power)

def afterBlocks (power b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block power)

def callResult (power b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address power b) s) (address power next)

def prepared (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult power b next (run args {s with pc:=0})

theorem block_length (power b : ℕ) (hb : b<6) :
    (block power b).length=(blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (power b : ℕ) (hb : b<6) :
    rawCommonZeroProgram power=beforeBlocks power b++block power b++afterBlocks power b := by
  interval_cases b <;> simp [rawCommonZeroProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (power b : ℕ) (hb : b<6) :
    (beforeBlocks power b).length=address power b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (power b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block power b=call power b next kernel) :
    rawCommonZeroProgram power=embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b hb]

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block power b=call power b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address power b) (steps : ℕ)
    (he : execute kernel steps {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (rawCommonZeroProgram power) (steps+1) initial=some (callResult power b next result) := by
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
    NLAToomDFSController.copy_self_execute (rawCommonZeroProgram power)
      (relocateState (beforeBlocks power b).length result) (address power next) hFetch

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 5) :
    Halted (rawCommonZeroProgram power) s := by
  change (rawCommonZeroProgram power)[s.pc]?=some .halt
  rw [hpc,root_split power 5 (by decide),←beforeBlocks_length power 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks power 5) (afterBlocks power 5) .halt

end NLABrentKungRawCommonZeroProgram
end
