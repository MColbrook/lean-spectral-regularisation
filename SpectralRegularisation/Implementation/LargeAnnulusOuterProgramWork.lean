module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterPreparationWork
public import SpectralRegularisation.Implementation.LargeAnnulusChainProgramWork
public import SpectralRegularisation.Implementation.ComplexMedianProgramWork
public import SpectralRegularisation.Implementation.AnnulusFreshMedianArenaWork
public import SpectralRegularisation.Implementation.AnnulusControllerFieldPreparationWork
public import SpectralRegularisation.Implementation.ComplexDiskFilterNormalizedWork

@[expose] public section

/-! Fixed median/annulus/filter controller. Every saved argument, fresh arena
advance, return, finite outer counter and branch is an ordinary instruction.
Only its execution proofs introduce logical labels for the stored values. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLALargeAnnulusOuterPreparation

def blockLengths (radix : ℕ) : List ℕ :=
  [12,8,3,3,6,2,153,7,(NLALargeAnnulusChainProgram.chainProgram radix).length,8,4,30,4,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def nextAddress (radix b : ℕ) (s : MachineState) : ℕ :=
  if b=8 then
    if s.indices 30004 < s.indices 3 then address radix 13 else address radix 9
  else if b=12 then
    if s.indices 30004 < s.indices 30014 then address radix 3 else address radix 13
  else address radix (b+1)

def returnInstruction (radix b : ℕ) : Instruction :=
  if b=8 then .indexBranchLT 30004 3 (address radix 13) (address radix 9)
  else if b=12 then .indexBranchLT 30004 30014 (address radix 3) (address radix 13)
  else .copy 0 0 (address radix (b+1))

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (returnInstruction radix b))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (program setupAssignments)
  | 1 => call radix 1 NLANaturalCeilLog.ceilLogProgram
  | 2 => call radix 2 (program budgetAssignments)
  | 3 => call radix 3 (program candidateAssignments)
  | 4 => call radix 4 NLAAnnulusFreshMedianArena.arenaProgram
  | 5 => call radix 5 (program saveArenaAssignments)
  | 6 => call radix 6 NLAComplexMedianProgram.medianProgram
  | 7 => call radix 7 queryArgsProgram
  | 8 => call radix 8 (NLALargeAnnulusChainProgram.chainProgram radix)
  | 9 => call radix 9 NLAAnnulusControllerFieldPreparation.filterArgsProgram
  | 10 => call radix 10 (program filterAssignments)
  | 11 => call radix 11 NLAComplexDiskFilterNormalized.normalizedProgram
  | 12 => call radix 12 (program advanceAssignments)
  | _ => [.halt]

def outerProgram (radix : ℕ) : Program := (List.range 14).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 14).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 14).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (s : MachineState) : MachineState := {s with pc:=nextAddress radix b s}

theorem block_length (radix b : ℕ) (hb : b < 14) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,
    setupAssignments,budgetAssignments,candidateAssignments,saveArenaAssignments,
    filterAssignments,advanceAssignments,queryArgsProgram_length,
    NLANaturalCeilLog.ceilLogProgram_length,NLAAnnulusFreshMedianArena.arenaProgram_length,
    NLAComplexMedianProgram.medianProgram_length,
    NLAAnnulusControllerFieldPreparation.filterArgsProgram_length,
    NLAComplexDiskFilterNormalized.normalizedProgram_length]

theorem program_split (radix b : ℕ) (hb : b < 14) :
    outerProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [outerProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 14) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block radix b=call radix b kernel) :
    outerProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (returnInstruction radix b) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 13)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (outerProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let start : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks radix b).length start=initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc:=address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) ticks start result he
  rw [←program_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) result hh
  rw [←program_at_call radix b kernel hb hBlock] at hFetch
  change (outerProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (returnInstruction radix b) at hFetch
  have hReturn : execute (outerProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    interval_cases b <;>
      try simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState]
    · by_cases hLt : result.indices 30004 < result.indices 3 <;>
        simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState,hLt]
    · by_cases hLt : result.indices 30004 < result.indices 30014 <;>
        simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState,hLt]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 13) :
    Halted (outerProgram radix) s := by
  change (outerProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 13 (by decide),←beforeBlocks_length radix 13 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 13) (afterBlocks radix 13) .halt

theorem outerProgram_length (radix : ℕ) :
    (outerProgram radix).length=address radix 13+1 := by
  rw [program_split radix 13 (by decide)]
  have hAfter : afterBlocks radix 13=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 13 (by decide)]
  rfl

theorem outerProgram_size (radix : ℕ) :
    (outerProgram radix).length=(NLALargeAnnulusChainProgram.chainProgram radix).length+241 := by
  rw [outerProgram_length]
  simp [address,blockLengths] <;> omega

theorem returned_memory (radix b : ℕ) (s : MachineState) :
    (returned radix b s).memory=s.memory := rfl
theorem returned_indices (radix b : ℕ) (s : MachineState) :
    (returned radix b s).indices=s.indices := rfl
theorem returned_reals (radix b : ℕ) (s : MachineState) :
    (returned radix b s).registers=s.registers := rfl

theorem returned_linear (radix b : ℕ) (s : MachineState) (h8 : b≠8) (h12 : b≠12) :
    (returned radix b s).pc=address radix (b+1) := by simp [returned,nextAddress,h8,h12]

theorem returned_chain (radix : ℕ) (s : MachineState) (hZero : s.indices 30004=0) :
    (returned radix 8 s).pc=if s.indices 3=0 then address radix 9 else address radix 13 := by
  by_cases ht : s.indices 3=0
  · simp [returned,nextAddress,hZero,ht]
  · have hp : 0 < s.indices 3 := Nat.pos_of_ne_zero ht
    simp [returned,nextAddress,hZero,ht,hp]

theorem returned_advance (radix : ℕ) (s : MachineState) (hZero : s.indices 30004=0) :
    (returned radix 12 s).pc=if s.indices 30014=0 then address radix 13 else address radix 3 := by
  by_cases ht : s.indices 30014=0
  · simp [returned,nextAddress,hZero,ht]
  · have hp : 0 < s.indices 30014 := Nat.pos_of_ne_zero ht
    simp [returned,nextAddress,hZero,ht,hp]

end NLALargeAnnulusOuterProgram
end
