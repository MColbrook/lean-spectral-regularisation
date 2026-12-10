module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork
public import SpectralRegularisation.Implementation.ToomPolynomialDivisionMachineWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Ordinary raw W/v counts, bases and fresh arena. The original-degree
saturation exponent is computed inside the linked RawPower program. -/
def powerAssignments : List Assignment := [
  .literal 7 0,.add 23000 27000 7,.add 23001 27001 7,
  .add 23002 27002 7,.add 23003 27003 7,.add 23004 27004 7]

def gcdAssignments : List Assignment := [
  .literal 7 0,.add 27100 0 7,.add 27101 19 7,.add 27102 18 7,
  .add 27103 16 7,.add 27104 17 7,.add 2000 19 7,.add 2001 0 7,
  .add 2002 18 7,.add 2003 16 7,.add 2004 17 7]

def divisionAssignments : List Assignment := [
  .literal 7 0,.add 27105 0 7,.add 27106 15 7,.add 27107 18 7,
  .add 1041 27101 7,.add 1045 0 7,.add 1040 27102 7,.add 1044 15 7,.add 1047 18 7]

/-- The next arena is computed as wb+(10+67*radix)*P. The exact Toom
scratchWords function is linear67*radix*P; no workspace address is supplied. -/
def normalizationAssignments (power : ℕ) : List Assignment := [
  .literal 7 0,.literal 27111 2,.mul 27108 1024 27111,.add 27108 1026 27108,
  .add 27109 1024 7,.literal 27112 (10+67*(2^power)),
  .mul 27110 1024 27112,.add 27110 1026 27110,.add 0 1024 7,.add 15 27108 7]

def finishAssignments : List Assignment := [
  .literal 7 0,.add 0 16 7,.add 16 27108 7,.add 17 27110 7,.add 18 27004 7]

def divisionProgram (power : ℕ) : Program :=
  NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power))

def blockLengths (power : ℕ) : List ℕ := [
  (program powerAssignments).length,(NLABrentKungRawPowerProgram.rawPowerProgram (2^power)).length,
  (program gcdAssignments).length,(NLAPolynomialFullGcdMonicRoot.monicGcdProgram power).length,
  (program divisionAssignments).length,(divisionProgram power).length,
  (program (normalizationAssignments power)).length,NLAPolynomialNormalization.normalizationProgram.length,
  (program finishAssignments).length,1]

def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum

def call (power b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))

def block (power : ℕ) : ℕ → Program
  | 0 => call power 0 1 (program powerAssignments)
  | 1 => call power 1 2 (NLABrentKungRawPowerProgram.rawPowerProgram (2^power))
  | 2 => call power 2 3 (program gcdAssignments)
  | 3 => call power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
  | 4 => call power 4 5 (program divisionAssignments)
  | 5 => call power 5 6 (divisionProgram power)
  | 6 => call power 6 7 (program (normalizationAssignments power))
  | 7 => call power 7 8 NLAPolynomialNormalization.normalizationProgram
  | 8 => call power 8 9 (program finishAssignments)
  | _ => [.halt]

def saturationProgram (power : ℕ) : Program := (List.range 10).flatMap (block power)

def beforeBlocks (power b : ℕ) : Program := ((List.range 10).take b).flatMap (block power)

def afterBlocks (power b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block power)

def callResult (power b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address power b) s) (address power next)

def prepared (power b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult power b next (run args {s with pc:=0})

theorem block_length (power b : ℕ) (hb : b<10) :
    (block power b).length=(blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length]

theorem root_split (power b : ℕ) (hb : b<10) :
    saturationProgram power=beforeBlocks power b++block power b++afterBlocks power b := by
  interval_cases b <;> simp [saturationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (power b : ℕ) (hb : b<10) :
    (beforeBlocks power b).length=address power b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (power b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block power b=call power b next kernel) :
    saturationProgram power=embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b hb]

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block power b=call power b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address power b) (steps : ℕ)
    (he : execute kernel steps {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (saturationProgram power) (steps+1) initial=some (callResult power b next result) := by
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
    NLAToomDFSController.copy_self_execute (saturationProgram power)
      (relocateState (beforeBlocks power b).length result) (address power next) hFetch

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 9) :
    Halted (saturationProgram power) s := by
  change (saturationProgram power)[s.pc]?=some .halt
  rw [hpc,root_split power 9 (by decide),←beforeBlocks_length power 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks power 9) (afterBlocks power 9) .halt

end NLABrentKungRawSaturationProgram
end
