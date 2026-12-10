module

/- One fixed35-entry program computes the source integer split choices.
   Reuses the existing eight-entry FixedNaturalQuotientWork proof/program
   twice (divisors20 and50), including every guard and subtraction. Integer
   quotients in later specifications are not extra machine instructions. -/
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSplitParameterProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 4407 0,.literal 4406 1,.literal 4408 3,.literal 4409 17,.literal 4410 49,
  .add 4400 0 4407,.mul 64 4400 4409]
def middleAssignments : List Assignment := [
  .add 4403 66 4407,.sub 4404 4400 4403,.add 4405 4400 4408,.add 64 4400 4410]
def returnAssignments : List Assignment := [
  .add 4401 66 4407,.sub 4402 4400 4401,.add 0 4400 4406,.add 1 4403 4407]
def blockLengths : List ℕ := [8,8,5,8,5,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address (b+1))))
def block : ℕ → Program
  | 0 => call 0 (program setupAssignments)
  | 1 => call 1 (NLAFixedNaturalQuotient.quotientProgram 20)
  | 2 => call 2 (program middleAssignments)
  | 3 => call 3 (NLAFixedNaturalQuotient.quotientProgram 50)
  | 4 => call 4 (program returnAssignments)
  | _ => [.halt]
def parameterProgram : Program := (List.range 6).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 6).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap block
def returned (b : ℕ) (s : MachineState) : MachineState := {s with pc:=address (b+1)}

theorem block_length (b : ℕ) (hb : b < 6) :
    (block b).length=(blockLengths).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,
    setupAssignments,middleAssignments,returnAssignments,NLAFixedNaturalQuotient.quotientProgram_length]


theorem program_split (b : ℕ) (hb : b < 6) :
    parameterProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [parameterProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b < 6) :
    (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (b : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block b=call b kernel) :
    parameterProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address (b+1))) := by
  rw [program_split b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length b (by omega)]

theorem execute_call (b : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block b=call b kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (parameterProgram) (ticks+1) initial=some (returned b result) := by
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
  change (parameterProgram)[(beforeBlocks b).length+result.pc]?=
    some (.copy 0 0 (address (b+1))) at hFetch
  have hReturn : execute (parameterProgram) 1 (relocateState (beforeBlocks b).length result)=
      some (returned b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (s : MachineState) (hpc : s.pc=address 5) :
    Halted (parameterProgram) s := by
  change (parameterProgram)[s.pc]?=some .halt
  rw [hpc,program_split 5 (by decide),←beforeBlocks_length 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 5) (afterBlocks 5) .halt

theorem parameterProgram_length :
    (parameterProgram).length=address 5+1 := by
  rw [program_split 5 (by decide)]
  have hAfter : afterBlocks 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length 5 (by decide)]
  rfl

theorem parameterProgram_size : parameterProgram.length=35 := by
  rw [parameterProgram_length]
  rfl

end NLARootSplitParameterProgram
end
