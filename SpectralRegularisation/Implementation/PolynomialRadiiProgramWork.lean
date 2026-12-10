module

/- Fixed ordinary raw-polynomial radius program. It computes the least
   Graeffe power and hull, allocates both endpoint arrays, then executes the
   complete zero/positive-array routine. Runtime sizes never change code. -/
public import SpectralRegularisation.Implementation.GraeffeHullCallerWork
public import SpectralRegularisation.Implementation.HullRadiusCompletionWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRadiiProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cacheAssignments : List Assignment := [
  .literal 3515 0,.literal 3516 1,.sub 3510 0 3516,
  .add 3511 17 3515,.add 3512 15 3515,.add 3509 197 3515,.add 3513 0 3515]

def arrayAssignments : List Assignment := [
  .literal 3514 2,.mul 3517 3514 3513,
  .add 198 171 3517,.add 199 198 3510,.add 196 199 3510,
  .add 195 3510 3515,.add 197 3509 3515,.add 190 3405 3515,
  .add 3518 198 3515,.add 3519 199 3515,.add 3520 196 3515]

def blockLengths (radix : ℕ) : List ℕ := [8,(NLAGraeffeHullExecution.program radix).length,
  12,343,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix (b+1))))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (program cacheAssignments)
  | 1 => call radix 1 (NLAGraeffeHullExecution.program radix)
  | 2 => call radix 2 (program arrayAssignments)
  | 3 => call radix 3 NLAHullRadiusCompletionProgram.completionProgram
  | _ => [.halt]

def radiiProgram (radix : ℕ) : Program := (List.range 5).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 5).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 5).drop (b+1)).flatMap (block radix)

theorem block_length (radix b : ℕ) (hb : b < 5) :
    (block radix b).length = (blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,cacheAssignments,arrayAssignments,
    NLAHullRadiusCompletionProgram.completionProgram_length]

theorem program_split (radix b : ℕ) (hb : b < 5) :
    radiiProgram radix = beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [radiiProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks radix b).length = address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 4)
    (hBlock : block radix b = call radix b kernel) :
    radiiProgram radix = embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix (b+1))) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

def returned (radix b : ℕ) (result : MachineState) : MachineState :=
  {result with pc := address radix (b+1)}

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 4)
    (hBlock : block radix b = call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc = address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0} = some result) (hh : Halted kernel result) :
    execute (radiiProgram radix) (ticks+1) initial = some (returned radix b result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source = initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc := address radix b+0} = initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) ticks source result he
  rw [←program_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix (b+1))) result hh
  rw [←program_at_call radix b kernel hb hBlock] at hFetch
  change (radiiProgram radix)[(beforeBlocks radix b).length+result.pc]? =
    some (.copy 0 0 (address radix (b+1))) at hFetch
  have hReturn : execute (radiiProgram radix) 1 (relocateState (beforeBlocks radix b).length result) =
      some (returned radix b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc = address radix 4) :
    Halted (radiiProgram radix) s := by
  change (radiiProgram radix)[s.pc]? = some .halt
  rw [hpc,program_split radix 4 (by decide),←beforeBlocks_length radix 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 4) (afterBlocks radix 4) .halt

theorem radiiProgram_length (radix : ℕ) : (radiiProgram radix).length = address radix 4+1 := by
  rw [program_split radix 4 (by decide)]
  have hAfter : afterBlocks radix 4 = [] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 4 (by decide)]
  rfl

end NLAPolynomialRadiiProgram
end
