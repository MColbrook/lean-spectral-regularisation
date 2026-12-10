module

/- Separately versioned count-slot normalization. Reuses ROOT SmallAnnulusProgramWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.RootMeanCountNormalizedQueryProgramWork
public import SpectralRegularisation.Implementation.SmallAnnulusOffsetWork

@[expose] public section

/-! One fixed finite three-query controller. A computed positive query tag
returns immediately. A zero tag executes the next prescribed offset call.
The third query returns in every case; its zero case is excluded by the
separately checked three-shell geometry in the execution theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusCountNormalizedProgram
open DeterministicSpectralRegularisation NLARootMeanCountNormalizedQueryProgram
  NLAAnnulusCountNormalizedUniformProgram NLASmallAnnulusOffset

def blockLengths (radix : ℕ) : List ℕ := [
  (meanQueryProgram radix).length,13,(uniformProgram radix).length,
  10,(uniformProgram radix).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def returnInstruction (radix b : ℕ) : Instruction :=
  if b=0 ∨ b=2 then .indexBranchLT 4609 3 (address radix 5) (address radix (b+1))
  else .copy 0 0 (address radix (b+1))

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (returnInstruction radix b))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (meanQueryProgram radix)
  | 1 => call radix 1 realOffsetProgram
  | 2 => call radix 2 (uniformProgram radix)
  | 3 => call radix 3 imaginaryOffsetProgram
  | 4 => call radix 4 (uniformProgram radix)
  | _ => [.halt]

def smallProgram (radix : ℕ) : Program:=(List.range 6).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program:=((List.range 6).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program:=((List.range 6).drop (b+1)).flatMap (block radix)

def nextAddress (radix b : ℕ) (s : MachineState) : ℕ :=
  if b=0 ∨ b=2 then
    if s.indices 4609<s.indices 3 then address radix 5 else address radix (b+1)
  else address radix (b+1)

def returned (radix b : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=nextAddress radix b s}

theorem block_length (radix b : ℕ) (hb : b<6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,realOffsetProgram_length,
    imaginaryOffsetProgram_length]

theorem program_split (radix b : ℕ) (hb : b<6) :
    smallProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [smallProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b<5)
    (hBlock : block radix b=call radix b kernel) :
    smallProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (returnInstruction radix b) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b<5)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (smallProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let source : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc:=address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) ticks source result he
  rw [←program_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) result hh
  rw [←program_at_call radix b kernel hb hBlock] at hFetch
  change (smallProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (returnInstruction radix b) at hFetch
  have hReturn : execute (smallProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    by_cases hBranch : b=0 ∨ b=2 <;>
      by_cases hLt : result.indices 4609<result.indices 3 <;>
      simp [execute,step,hFetch,returned,nextAddress,relocateState,returnInstruction,hBranch,hLt]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem returned_thin (radix b : ℕ) (hb : b=0 ∨ b=2) (s : MachineState)
    (hZero : s.indices 4609=0) (hThin : s.indices 3=0) :
    (returned radix b s).pc=address radix (b+1) := by
  simp [returned,nextAddress,hb,hZero,hThin]

theorem returned_positive (radix b : ℕ) (hb : b=0 ∨ b=2) (s : MachineState)
    (hZero : s.indices 4609=0) (hPositive : 0<s.indices 3) :
    (returned radix b s).pc=address radix 5 := by
  simp [returned,nextAddress,hb,hZero,hPositive]

theorem returned_sequential (radix b : ℕ) (hb : ¬(b=0 ∨ b=2)) (s : MachineState) :
    (returned radix b s).pc=address radix (b+1) := by
  simp [returned,nextAddress,hb]

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    Halted (smallProgram radix) s := by
  change (smallProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5) .halt

theorem smallProgram_length (radix : ℕ) : (smallProgram radix).length=address radix 5+1 := by
  rw [program_split radix 5 (by decide)]
  have hAfter : afterBlocks radix 5=[]:=rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 5 (by decide)]
  rfl

theorem smallProgram_size (radix : ℕ) : (smallProgram radix).length=
    3*(NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+537 := by
  rw [smallProgram_length]
  simp [address,blockLengths,meanQueryProgram_size,uniformProgram_size] <;> omega

end NLASmallAnnulusCountNormalizedProgram
end
