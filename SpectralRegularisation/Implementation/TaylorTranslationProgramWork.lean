module

/- One fixed ordinary field/index fast Taylor controller per static Toom
   radix. Runtime counts never generate instructions. The center is copied
   before the scaling loop reuses its original real registers. -/
public import SpectralRegularisation.Implementation.TaylorScalingProgramWork
public import SpectralRegularisation.Implementation.TaylorDescaleMachineWork
public import SpectralRegularisation.Implementation.ToomRootExecutionWork

@[expose] public section

noncomputable section
namespace NLATaylorTranslationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 3603 0,.literal 3609 2,.add 3600 0 3603,.add 3601 15 3603,.add 3602 17 3603,
  .mul 3608 3600 3609,.add 3604 3602 3603,.add 3605 3604 3608,
  .add 3606 3605 3608,.add 3607 3606 3608,.add 3607 3607 3608,
  .add 16 3604 3603,.add 17 3605 3603]

def productAssignments : List Assignment := [
  .add 0 3600 3603,.add 15 3604 3603,.add 16 3605 3603,
  .add 17 3606 3603,.add 18 3607 3603]

def descaleAssignments : List Assignment := [
  .add 0 3600 3603,.add 15 3606 3603,.add 16 3601 3603]

def restoreAssignments : List Assignment := [
  .add 0 3600 3603,.add 15 3601 3603,.add 17 3602 3603]

def cachePrefix : Program := [.copy 10 0 1,.copy 11 1 2]
def cacheProgram : Program := embedProgram cachePrefix (program cacheAssignments) [] .halt

def blockLengths (radix : ℕ) : List ℕ :=
  [16,41,6,(NLAToomRootProgram.rootProgram radix).length,4,26,4,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 cacheProgram
  | 1 => call radix 1 NLATaylorScalingMachine.scalingProgram
  | 2 => call radix 2 (program productAssignments)
  | 3 => call radix 3 (NLAToomRootProgram.rootProgram radix)
  | 4 => call radix 4 (program descaleAssignments)
  | 5 => call radix 5 NLATaylorDescaleMachine.descaleProgram
  | 6 => call radix 6 (program restoreAssignments)
  | _ => [.halt]

def translationProgram (radix : ℕ) : Program := (List.range 8).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 8).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (result : MachineState) : MachineState :=
  {result with pc := address radix (b+1)}

theorem cacheProgram_length : cacheProgram.length=16 := by
  simp [cacheProgram,embedProgram,cachePrefix,program_length,cacheAssignments]

theorem block_length (radix b : ℕ) (hb : b < 8) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,cacheProgram_length,program_length,
    productAssignments,descaleAssignments,restoreAssignments,
    NLATaylorScalingMachine.scalingProgram_length,NLATaylorDescaleMachine.descaleProgram_length]

theorem program_split (radix b : ℕ) (hb : b < 8) :
    translationProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [translationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 8) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block radix b=call radix b kernel) :
    translationProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 7)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (translationProgram radix) (ticks+1) initial=some (returned radix b result) := by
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
  change (translationProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (translationProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 7) :
    Halted (translationProgram radix) s := by
  change (translationProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 7 (by decide),←beforeBlocks_length radix 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 7) (afterBlocks radix 7) .halt

theorem translationProgram_length (radix : ℕ) : (translationProgram radix).length=address radix 7+1 := by
  rw [program_split radix 7 (by decide)]
  have hAfter : afterBlocks radix 7=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 7 (by decide)]
  rfl

theorem translationProgram_size (radix : ℕ) :
    (translationProgram radix).length=(NLAToomRootProgram.rootProgram radix).length+98 := by
  rw [translationProgram_length]
  simp [address,blockLengths]
  omega

end NLATaylorTranslationProgram
end
