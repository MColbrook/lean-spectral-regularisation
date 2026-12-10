module

/- One fixed ordinary radius query copies the original polynomial into its
   derived arena buffer before translation. Original coefficients are read-only.
   Center words are cached above every child's proved real-register frame. -/
public import SpectralRegularisation.Implementation.TranslatedRadiiInputWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
namespace NLAReadOnlyRadiiProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 4206 0,.add 4200 0 4206,.add 4201 15 4206,.add 4202 17 4206,
  .add 4205 197 4206,.literal 4207 2,.mul 4208 4200 4207,
  .add 4203 4202 4206,.add 4204 4202 4208,
  .add 1 4200 4206,.add 16 4201 4206,.add 17 4203 4206]

def queryAssignments : List Assignment := [
  .add 0 4200 4206,.add 15 4203 4206,.add 17 4204 4206,.add 197 4205 4206]

def restoreAssignments : List Assignment := [
  .add 0 4200 4206,.add 15 4201 4206,.add 17 4202 4206,.add 197 4205 4206]

def cachePrefix : Program := [.copy 250 0 1,.copy 251 1 2]
def centerPrefix : Program := [.copy 0 250 1,.copy 1 251 2]
def cacheProgram : Program := embedProgram cachePrefix (program cacheAssignments) [] .halt
def centerProgram (assignments : List Assignment) : Program := embedProgram centerPrefix (program assignments) [] .halt

def blockLengths (radix : ℕ) : List ℕ :=
  [15,41,7,(NLATranslatedRadiiProgram.translatedRadiiProgram radix).length,7,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 cacheProgram
  | 1 => call radix 1 NLAPolynomialPadCopy.padCopyProgram
  | 2 => call radix 2 (centerProgram queryAssignments)
  | 3 => call radix 3 (NLATranslatedRadiiProgram.translatedRadiiProgram radix)
  | 4 => call radix 4 (centerProgram restoreAssignments)
  | _ => [.halt]

def readOnlyRadiiProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (result : MachineState) : MachineState :=
  {result with pc := address radix (b+1)}

theorem block_length (radix b : ℕ) (hb : b < 6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,queryAssignments,restoreAssignments,cacheProgram,centerProgram,cachePrefix,centerPrefix,embedProgram,NLAPolynomialPadCopy.padCopyProgram_length]

theorem program_split (radix b : ℕ) (hb : b < 6) :
    readOnlyRadiiProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [readOnlyRadiiProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block radix b=call radix b kernel) :
    readOnlyRadiiProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (readOnlyRadiiProgram radix) (ticks+1) initial=some (returned radix b result) := by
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
  change (readOnlyRadiiProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (readOnlyRadiiProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    Halted (readOnlyRadiiProgram radix) s := by
  change (readOnlyRadiiProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5) .halt

theorem readOnlyRadiiProgram_length (radix : ℕ) :
    (readOnlyRadiiProgram radix).length=address radix 5+1 := by
  rw [program_split radix 5 (by decide)]
  have hAfter : afterBlocks radix 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 5 (by decide)]
  rfl

theorem readOnlyRadiiProgram_size (radix : ℕ) :
    (readOnlyRadiiProgram radix).length=
      (NLATranslatedRadiiProgram.translatedRadiiProgram radix).length+71 := by
  rw [readOnlyRadiiProgram_length]
  simp [address,blockLengths]
  omega

end NLAReadOnlyRadiiProgram
end
