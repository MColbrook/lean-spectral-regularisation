module

/- One fixed ordinary program computes Taylor translation and then all
   distance intervals. B is cached before either child reuses its index. -/
public import SpectralRegularisation.Implementation.TaylorTranslationCallerWork
public import SpectralRegularisation.Implementation.PolynomialRadiiOrderedWork

@[expose] public section

noncomputable section
namespace NLATranslatedRadiiProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [.literal 4001 0,.add 4000 197 4001]
def restoreAssignments : List Assignment := [.add 197 4000 4001]

def blockLengths (radix : ℕ) : List ℕ :=
  [3,(NLATaylorTranslationProgram.translationProgram radix).length,2,
    (NLAPolynomialRadiiProgram.radiiProgram radix).length,1]
def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))
def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (program cacheAssignments)
  | 1 => call radix 1 (NLATaylorTranslationProgram.translationProgram radix)
  | 2 => call radix 2 (program restoreAssignments)
  | 3 => call radix 3 (NLAPolynomialRadiiProgram.radiiProgram radix)
  | _ => [.halt]
def translatedRadiiProgram (radix : ℕ) : Program := (List.range 5).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 5).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 5).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (result : MachineState) : MachineState :=
  {result with pc := address radix (b+1)}

theorem block_length (radix b : ℕ) (hb : b < 5) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,restoreAssignments]

theorem program_split (radix b : ℕ) (hb : b < 5) :
    translatedRadiiProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [translatedRadiiProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 4)
    (hBlock : block radix b=call radix b kernel) :
    translatedRadiiProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 4)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (translatedRadiiProgram radix) (ticks+1) initial=some (returned radix b result) := by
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
  change (translatedRadiiProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (translatedRadiiProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 4) :
    Halted (translatedRadiiProgram radix) s := by
  change (translatedRadiiProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 4 (by decide),←beforeBlocks_length radix 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 4) (afterBlocks radix 4) .halt

theorem translatedRadiiProgram_length (radix : ℕ) :
    (translatedRadiiProgram radix).length=address radix 4+1 := by
  rw [program_split radix 4 (by decide)]
  have hAfter : afterBlocks radix 4=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 4 (by decide)]
  rfl

theorem translatedRadiiProgram_size (radix : ℕ) :
    (translatedRadiiProgram radix).length=
      (NLATaylorTranslationProgram.translationProgram radix).length+
      (NLAPolynomialRadiiProgram.radiiProgram radix).length+6 := by
  rw [translatedRadiiProgram_length]
  simp [address,blockLengths]
  omega

end NLATranslatedRadiiProgram
end
