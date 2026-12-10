module

/- Separately versioned tail-normalized controller. This is a controlled
   fork of ROOT frozen AnnulusTriageProgramWork (static layout proofs reused
   with attribution, not credited as new mathematics). Only block4 return
   writes count4+zero4609 into count1; early positive query returns retain
   their original count1. No final weak-OR slot selector is assumed.

   One finite raw-query/count-branch/psi/array-shell controller. The zero and
   cached g/h words are derived/preserved by its query and parameter prefix;
   this module only proves the fixed code layout and call composition. -/
public import SpectralRegularisation.Implementation.AnnulusTriageProgramWork
public import SpectralRegularisation.Implementation.AnnulusMidpointProgramWork
public import SpectralRegularisation.Implementation.AnnulusCountBranchMachineWork
public import SpectralRegularisation.Implementation.AnnulusGapShellMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAAnnulusCountBranchMachine NLAAnnulusGapShellMachine

def setupAssignments : List Assignment := [.add 1 4401 4609,.add 2 4402 4609]

def blockLengths (radix : ℕ) : List ℕ := [
  (NLAAnnulusMidpointProgram.midpointQueryProgram radix).length,6,7,3,27,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def returnInstruction (radix b : ℕ) : Instruction :=
  if b=1 then .indexBranchLT 4609 3 (address radix 5) (address radix 2)
  else if b=4 then .indexAdd 1 4 4609 (address radix 5)
  else .copy 0 0 (address radix (b+1))

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (returnInstruction radix b))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (NLAAnnulusMidpointProgram.midpointQueryProgram radix)
  | 1 => call radix 1 countBranchProgram
  | 2 => call radix 2 NLAAnnulusPsiMachine.psiProgram
  | 3 => call radix 3 (program setupAssignments)
  | 4 => call radix 4 gapShellProgram
  | _ => [.halt]

def triageProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)
def returned (radix b : ℕ) (s : MachineState) : MachineState :=
  if b=4 then {s with pc:=address radix 5,indices:=Function.update s.indices 1 (s.indices 4+s.indices 4609)}
  else {s with pc:=address radix (b+1)}

theorem block_length (radix b : ℕ) (hb : b < 6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,setupAssignments,
    countBranchProgram_length,NLAAnnulusPsiMachine.psiProgram_length,gapShellProgram_size]

theorem program_split (radix b : ℕ) (hb : b < 6) :
    triageProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [triageProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b < 5)
    (hBlock : block radix b=call radix b kernel) :
    triageProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (returnInstruction radix b) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b < 5) (hNot : b≠1)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (triageProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let source : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b (by omega)]
    change {initial with pc:=address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) ticks source result he
  rw [←program_at_call radix b kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (returnInstruction radix b) result hh
  rw [←program_at_call radix b kernel hb hBlock] at hFetch
  change (triageProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (returnInstruction radix b) at hFetch
  have hReturn : execute (triageProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    by_cases hFour : b=4
    · subst b
      simp [execute,step,hFetch,returned,relocateState,returnInstruction]
    · simp [execute,step,hFetch,returned,relocateState,returnInstruction,hNot,hFour]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    Halted (triageProgram radix) s := by
  change (triageProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5) .halt

theorem triageProgram_length (radix : ℕ) :
    (triageProgram radix).length=address radix 5+1 := by
  rw [program_split radix 5 (by decide)]
  have hAfter : afterBlocks radix 5=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 5 (by decide)]
  rfl

theorem triageProgram_size (radix : ℕ) :
    (triageProgram radix).length=
      (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+122 := by
  rw [triageProgram_length]
  simp [address,blockLengths,NLAAnnulusMidpointProgram.midpointQueryProgram_size]


theorem original_addresses (radix b : ℕ) :
    address radix b=NLAAnnulusTriageProgram.address radix b := rfl

theorem returned_pc (radix b : ℕ) (s : MachineState) :
    (returned radix b s).pc=address radix (b+1) := by
  by_cases hb : b=4
  · subst b; rfl
  · simp [returned,hb]

theorem returned_memory_reals (radix b : ℕ) (s : MachineState) :
    (returned radix b s).memory=s.memory ∧ (returned radix b s).registers=s.registers := by
  by_cases hb : b=4 <;> simp [returned,hb]

theorem returned_index_frame (radix b i : ℕ) (s : MachineState) (hi : i≠1) :
    (returned radix b s).indices i=s.indices i := by
  by_cases hb : b=4 <;> simp [returned,hb,Function.update_of_ne hi]

theorem returned_tail_count (radix : ℕ) (s : MachineState) (hZero : s.indices 4609=0) :
    (returned radix 4 s).indices 1=s.indices 4 := by simp [returned,hZero]

end NLAAnnulusCountNormalizedProgram
end
