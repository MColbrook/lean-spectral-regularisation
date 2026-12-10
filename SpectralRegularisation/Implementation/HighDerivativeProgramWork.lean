module

/- One fixed148-entry high-derivative preparation program. It executes
   factorial scaling once, extracts only the needed high-derivative prefix,
   and executes degree discovery plus guarded monic normalization. Original
   coefficients are read-only. The derivative order is an ordinary index. -/
public import SpectralRegularisation.Implementation.HighDerivativeDomainWork
public import SpectralRegularisation.Implementation.TaylorScalingProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAHighDerivativeProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 4304 0,.literal 4305 1,.literal 4306 2,
  .add 4300 0 4304,.add 4301 1 4304,.add 4302 15 4304,.add 4303 17 4304,
  .mul 4307 4300 4306,.add 4308 4303 4304,.add 4309 4308 4307,
  .add 4310 4309 4307,.add 4313 4310 4307,.sub 4312 4300 4301,.sub 4311 4312 4305,
  .add 16 4308 4304,.add 17 4309 4304]

def descaleAssignments : List Assignment := [
  .add 0 4312 4304,.add 15 4308 4304,.add 16 4310 4304]

def normalizationAssignments : List Assignment := [
  .add 0 4312 4304,.add 15 4310 4304]

def returnAssignments : List Assignment := [
  .add 0 4312 4304,.add 15 4310 4304,.add 17 4313 4304,.add 1 4311 4304]

def cachePrefix : Program := [.literal 0 0 1,.literal 1 0 2]
def cacheProgram : Program := embedProgram cachePrefix (program cacheAssignments) [] .halt
def blockLengths : List ℕ := [19,41,4,26,3,49,5,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address (b+1))))
def block : ℕ → Program
  | 0 => call 0 cacheProgram
  | 1 => call 1 NLATaylorScalingMachine.scalingProgram
  | 2 => call 2 (program descaleAssignments)
  | 3 => call 3 NLATaylorDescaleMachine.descaleProgram
  | 4 => call 4 (program normalizationAssignments)
  | 5 => call 5 NLAPolynomialNormalization.normalizationProgram
  | 6 => call 6 (program returnAssignments)
  | _ => [.halt]
def derivativeProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block
def returned (b : ℕ) (result : MachineState) : MachineState := {result with pc := address (b+1)}

theorem block_length (b : ℕ) (hb : b < 8) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,descaleAssignments,normalizationAssignments,returnAssignments,cacheProgram,cachePrefix,embedProgram,NLATaylorScalingMachine.scalingProgram_length,NLATaylorDescaleMachine.descaleProgram_length,NLAPolynomialNormalization.normalizationProgram_length]

theorem program_split (b : ℕ) (hb : b < 8) :
    derivativeProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [derivativeProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 8) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block b=call b kernel) :
    derivativeProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address (b+1))) := by
  rw [program_split b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length b (by omega)]

theorem execute_call (b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block b=call b kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (derivativeProgram) (ticks+1) initial=some (returned b result) := by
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
  change (derivativeProgram)[(beforeBlocks b).length+result.pc]?=
    some (.copy 0 0 (address (b+1))) at hFetch
  have hReturn : execute (derivativeProgram) 1 (relocateState (beforeBlocks b).length result)=
      some (returned b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) :
    Halted (derivativeProgram) s := by
  change (derivativeProgram)[s.pc]?=some .halt
  rw [hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 7) (afterBlocks 7) .halt

theorem derivativeProgram_length :
    (derivativeProgram).length=address 7+1 := by
  rw [program_split 7 (by decide)]
  have hAfter : afterBlocks 7=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length 7 (by decide)]
  rfl

theorem derivativeProgram_size : derivativeProgram.length=148 := by
  rw [derivativeProgram_length]
  rfl

end NLAHighDerivativeProgram
end
