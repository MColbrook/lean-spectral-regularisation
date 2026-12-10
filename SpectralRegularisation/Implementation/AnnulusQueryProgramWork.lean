module

/- One fixed ordinary coefficient-to-annulus query. The threshold and psi
   are computed by charged programs; no prepared intervals or scalar oracle. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiProgramWork
public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork
public import SpectralRegularisation.Implementation.AnnulusPsiMachineWork
public import SpectralRegularisation.Implementation.AnnulusScanRootWork

@[expose] public section

noncomputable section
namespace NLAAnnulusQueryProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def startAssignments : List Assignment := [
  .literal 4609 0,.literal 4608 1,.literal 4607 3,
  .sub 4600 0 4608,.add 4601 15 4609,.add 4602 17 4609,
  .add 4603 197 4609,.add 4604 197 4607,
  .add 4605 3518 4609,.add 4606 3519 4609]

def scanAssignments : List Assignment := [
  .add 0 4600 4609,.add 15 4605 4609,.add 16 4606 4609]

def powerInputProgram : Program := [
  .copy 4600 0 1,.copy 4601 1 2,.indexToReal 0 4604 3,.literal 5 (1/2) 4,.halt]

def etaProgram : Program := [.copy 0 4 1,.halt]

def blockLengths (radix : ℕ) : List ℕ := [
  (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length,
  11,5,22,4,2,7,22,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix)
  | 1 => call radix 1 (program startAssignments)
  | 2 => call radix 2 powerInputProgram
  | 3 => call radix 3 NLAScalarIntegerPower.powerProgram
  | 4 => call radix 4 (program scanAssignments)
  | 5 => call radix 5 etaProgram
  | 6 => call radix 6 NLAAnnulusPsiMachine.psiProgram
  | 7 => call radix 7 NLAAnnulusScanMachine.scanProgram
  | _ => [.halt]

def annulusQueryProgram (radix : ℕ) : Program := (List.range 9).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 9).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (s : MachineState) : MachineState := {s with pc:=address radix (b+1)}

theorem block_length (radix b : ℕ) (hb : b < 9) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,
    startAssignments,scanAssignments,powerInputProgram,etaProgram,
    NLAScalarIntegerPower.powerProgram_length,NLAAnnulusPsiMachine.psiProgram_length,
    NLAAnnulusScanMachine.scanProgram_length]


theorem program_split (radix b : ℕ) (hb : b < 9) :
    annulusQueryProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [annulusQueryProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 9) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block radix b=call radix b kernel) :
    annulusQueryProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (annulusQueryProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc := address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) ticks source result he
  rw [←program_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) result hh
  rw [←program_at_call radix b kernel hb hBlock] at hFetch
  change (annulusQueryProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (annulusQueryProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 8) :
    Halted (annulusQueryProgram radix) s := by
  change (annulusQueryProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 8 (by decide),←beforeBlocks_length radix 8 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 8) (afterBlocks radix 8) .halt

theorem annulusQueryProgram_length (radix : ℕ) :
    (annulusQueryProgram radix).length=address radix 8+1 := by
  rw [program_split radix 8 (by decide)]
  have hAfter : afterBlocks radix 8=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 8 (by decide)]
  rfl

theorem annulusQueryProgram_size (radix : ℕ) :
    (annulusQueryProgram radix).length=
      (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+74 := by
  rw [annulusQueryProgram_length]
  simp [address,blockLengths]

end NLAAnnulusQueryProgram
end
