module

/- One fixed60-entry precision preparation from ordinary natural metadata.
   B=b+20m+20; eta=2^(-B)/8; a=eta/(100s). An actual ceil-log loop
   computes the derivative coefficient request d*(B+clog2(3200ds)+1).
   There is no logarithm/power/real-to-index instruction. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork
public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootRadiusEndpointsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPrecisionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def precisionB (m b : ℕ) : ℕ := b+20*m+20
def ceilInput (d s : ℕ) : ℕ := 3200*d*s
def childExponent (m d s b : ℕ) : ℕ := d*(precisionB m b+Nat.clog 2 (ceilInput d s)+1)

def initialAssignments : List Assignment := [
  .literal 4509 0,.literal 4508 20,.literal 4507 3,.literal 4506 1,
  .mul 197 4400 4508,.add 197 197 4500,.add 197 197 4508,.add 4502 197 4507,
  .literal 4511 3200,.mul 105 4404 4405,.mul 105 105 4511]
def finalAssignments : List Assignment := [
  .add 4503 100 197,.add 4503 4503 4506,.mul 4501 4404 4503,
  .add 0 4404 4506,.add 1 4404 4509]
def powerInputProgram : Program := [.indexToReal 0 4502 1,.literal 5 (1/2) 2,.halt]
def saveEtaProgram : Program := [.copy 250 4 1,.halt]
def finalFieldProgram : Program := [
  .indexToReal 7 4405 1,.literal 8 100 2,.mul 7 7 8 3,.div 251 250 7 4,.copy 0 250 5,.halt]
def blockLengths : List ℕ := [12,3,22,2,8,6,6,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address (b+1))))
def block : ℕ → Program
  | 0 => call 0 (program initialAssignments)
  | 1 => call 1 powerInputProgram
  | 2 => call 2 NLAScalarIntegerPower.powerProgram
  | 3 => call 3 saveEtaProgram
  | 4 => call 4 NLANaturalCeilLog.ceilLogProgram
  | 5 => call 5 (program finalAssignments)
  | 6 => call 6 finalFieldProgram
  | _ => [.halt]
def precisionProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block
def returned (b : ℕ) (s : MachineState) : MachineState := {s with pc:=address (b+1)}

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,
    initialAssignments,finalAssignments,powerInputProgram,saveEtaProgram,finalFieldProgram,
    NLAScalarIntegerPower.powerProgram_length,NLANaturalCeilLog.ceilLogProgram_length]


theorem program_split (b : ℕ) (hb : b < 8) :
    precisionProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [precisionProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block b=call b kernel) :
    precisionProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address (b+1))) := by
  rw [program_split b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length b (by omega)]

theorem execute_call (b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block b=call b kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (precisionProgram) (ticks+1) initial=some (returned b result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks b).length source=initial := by
    rw [beforeBlocks_length b (by omega)]
    change {initial with pc := address b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) ticks source result he
  rw [←program_at_call b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) result hh
  rw [←program_at_call b kernel hb hBlock] at hFetch
  change (precisionProgram)[(beforeBlocks b).length+result.pc]?=
    some (.copy 0 0 (address (b+1))) at hFetch
  have hReturn : execute (precisionProgram) 1 (relocateState (beforeBlocks b).length result)=
      some (returned b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted (precisionProgram) s := by
  change (precisionProgram)[s.pc]?=some .halt
  rw [hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 7) (afterBlocks 7) .halt

theorem precisionProgram_length :
    (precisionProgram).length=address 7+1 := by
  rw [program_split 7 (by decide)]
  have hAfter : afterBlocks 7=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length 7 (by decide)]
  rfl

theorem precisionProgram_size : precisionProgram.length=60 := by
  rw [precisionProgram_length]
  rfl

end NLARootPrecisionProgram
end
