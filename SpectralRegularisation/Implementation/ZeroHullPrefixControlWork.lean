module

/- A fixed 79-entry program reads the hull's bottom index, computes the
   source zero-radius endpoints by field operations, and writes the prefix.
   The three reused numerical programs never evaluate logarithms or roots. -/
public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork
public import SpectralRegularisation.Implementation.RadiusEnlargementMachineWork
public import SpectralRegularisation.Implementation.RadiusEndpointBlockWriterWork

@[expose] public section

noncomputable section
namespace NLAZeroHullPrefixControl
open DeterministicSpectralRegularisation

def loadSetup : Program := [
  .indexLiteral 7 0 1,.indexAdd 5 171 7 2,.halt]

def powerSetup : Program := [
  .indexLiteral 3505 3 1,.indexAdd 3506 197 3505 2,
  .indexToReal 0 3506 3,.literal 5 (1/2) 4,
  .indexAdd 3507 1 7 5,.halt]

def enlargeSetup : Program := [
  .literal 13 0 1,.copy 14 4 2,.indexAdd 141 195 7 3,.halt]

def writerSetup : Program := [
  .indexLiteral 160 0 1,.indexAdd 161 3507 7 2,.halt]

def address : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 23 | 3 => 29 | 4 => 51
  | 5 => 55 | 6 => 65 | 7 => 68 | _ => 78

def call (b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address (b+1))))

def block : ℕ → Program
  | 0 => call 0 loadSetup
  | 1 => call 1 NLANaturalDecoder.wordDecoderProgram
  | 2 => call 2 powerSetup
  | 3 => call 3 NLAScalarIntegerPower.powerProgram
  | 4 => call 4 enlargeSetup
  | 5 => call 5 NLARadiusEnlargementMachine.enlargementProgram
  | 6 => call 6 writerSetup
  | 7 => call 7 NLARadiusEndpointBlockWriter.writerProgram
  | _ => [.halt]

def prefixProgram : Program := (List.range 9).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 9).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 9).drop (b+1)).flatMap block

theorem prefixProgram_length : prefixProgram.length = 79 := by decide

theorem prefix_split (b : ℕ) (hb : b < 9) :
    prefixProgram = beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [prefixProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 9) : (beforeBlocks b).length = address b := by
  interval_cases b <;> norm_num [beforeBlocks,address,List.range_succ,block,call,loadSetup,
    powerSetup,enlargeSetup,writerSetup,NLANaturalDecoder.wordDecoderProgram_length,
    NLAScalarIntegerPower.powerProgram_length,NLARadiusEnlargementMachine.enlargementProgram_length,
    NLARadiusEndpointBlockWriter.writerProgram_length]

theorem program_at_call (b : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b kernel) :
    prefixProgram = embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address (b+1))) := by
  rw [prefix_split b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length b (by omega)]

def returned (b : ℕ) (result : MachineState) : MachineState :=
  {result with pc := address (b+1)}

theorem execute_call (b : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block b = call b kernel) (initial result : MachineState)
    (hpc : initial.pc = address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0} = some result) (hh : Halted kernel result) :
    execute prefixProgram (ticks+1) initial = some (returned b result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks b).length source = initial := by
    rw [beforeBlocks_length b (by omega)]
    change {initial with pc := address b+0} = initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) ticks source result he
  rw [←program_at_call b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) result hh
  rw [←program_at_call b kernel hb hBlock] at hFetch
  change prefixProgram[(beforeBlocks b).length+result.pc]? =
    some (.copy 0 0 (address (b+1))) at hFetch
  have hReturn : execute prefixProgram 1 (relocateState (beforeBlocks b).length result) =
      some (returned b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem prefix_halted (s : MachineState) (hpc : s.pc = 78) : Halted prefixProgram s := by
  change prefixProgram[s.pc]? = some .halt
  rw [hpc]
  change prefixProgram[address 8]? = some .halt
  rw [prefix_split 8 (by decide),←beforeBlocks_length 8 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 8) (afterBlocks 8) .halt

end NLAZeroHullPrefixControl
end
