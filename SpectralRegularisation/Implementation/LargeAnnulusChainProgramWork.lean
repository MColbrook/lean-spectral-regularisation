module

public import SpectralRegularisation.Implementation.LargeAnnulusChainPreparationWork
public import SpectralRegularisation.Implementation.AnnulusChainDepthMachineWork

@[expose] public section

/-! One fixed finite-chain program. The depth is computed from the ordinary
input degree, each complete three-query iteration is a relocated call, and
all returns/counter updates/branches are charged instructions. The code has
no data-dependent expansion, supplied chain trace or runtime logarithm.
The relocation architecture is reused from LargeAnnulusIterationProgramWork. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainProgram
open DeterministicSpectralRegularisation NLALargeAnnulusChainPreparation
  NLAAnnulusChainDepthMachine

def blockLengths (radix : ℕ) : List ℕ:=[7,14,
  (NLALargeAnnulusIterationProgram.iterationProgram radix).length,9,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def returnInstruction (radix b : ℕ) : Instruction:=
  if b=0 then .copy 0 0 (address radix 1)
  else if b=1 then .indexAdd 30030 30020 30024 (address radix 2)
  else if b=2 then .indexBranchLT 30024 3 (address radix 4) (address radix 3)
  else .indexBranchLT 30024 30030 (address radix 2) (address radix 4)

def call (radix b : ℕ) (kernel : Program) : Program:=
  kernel.map (relocateInstruction (address radix b) (returnInstruction radix b))

def block (radix : ℕ) : ℕ→Program
  | 0=>call radix 0 NLALargeAnnulusChainPreparation.setupProgram
  | 1=>call radix 1 depthProgram
  | 2=>call radix 2 (NLALargeAnnulusIterationProgram.iterationProgram radix)
  | 3=>call radix 3 continuationProgram
  | _=>[.halt]

def chainProgram (radix : ℕ) : Program:=(List.range 5).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (block radix)

def nextAddress (radix b : ℕ) (s : MachineState) : ℕ:=
  if b=0 then address radix 1
  else if b=1 then address radix 2
  else if b=2 then
    if s.indices 30024<s.indices 3 then address radix 4 else address radix 3
  else if s.indices 30024<s.indices 30030 then address radix 2 else address radix 4

def returned (radix b : ℕ) (s : MachineState) : MachineState:=
  let t:=if b=1 then {s with indices:=Function.update s.indices 30030 (s.indices 30020+s.indices 30024)} else s
  {t with pc:=nextAddress radix b s}

theorem block_length (radix b : ℕ) (hb : b<5) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,
    NLALargeAnnulusChainPreparation.setupProgram_length,depthProgram_length,
    continuationProgram_length]

theorem program_split (radix b : ℕ) (hb : b<5) :
    chainProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [chainProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<5) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b<4)
    (hBlock : block radix b=call radix b kernel) :
    chainProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (returnInstruction radix b) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b<4)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (chainProgram radix) (ticks+1) initial=some (returned radix b result) := by
  let start : MachineState:={initial with pc:=0}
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
  change (chainProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (returnInstruction radix b) at hFetch
  have hReturn : execute (chainProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    interval_cases b
    · simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState]
    · simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState]
    · by_cases hLt : result.indices 30024<result.indices 3 <;>
        simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState,hLt]
    · by_cases hLt : result.indices 30024<result.indices 30030 <;>
        simp [execute,step,hFetch,returned,nextAddress,returnInstruction,relocateState,hLt]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 4) :
    Halted (chainProgram radix) s := by
  change (chainProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 4 (by decide),←beforeBlocks_length radix 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 4) (afterBlocks radix 4) .halt

theorem chainProgram_length (radix : ℕ) :
    (chainProgram radix).length=address radix 4+1 := by
  rw [program_split radix 4 (by decide)]
  have hAfter : afterBlocks radix 4=[]:=rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 4 (by decide)]
  rfl

theorem chainProgram_size (radix : ℕ) : (chainProgram radix).length=
    (NLALargeAnnulusIterationProgram.iterationProgram radix).length+31 := by
  rw [chainProgram_length]
  simp [address,blockLengths] <;> omega

theorem returned_memory (radix b : ℕ) (s : MachineState) :
    (returned radix b s).memory=s.memory := by
  by_cases hb : b=1 <;> simp [returned,hb]

theorem returned_reals (radix b : ℕ) (s : MachineState) :
    (returned radix b s).registers=s.registers := by
  by_cases hb : b=1 <;> simp [returned,hb]

theorem returned_index_frame (radix b : ℕ) (s : MachineState) (i : ℕ) (hi : i≠30030) :
    (returned radix b s).indices i=s.indices i := by
  by_cases hb : b=1 <;> simp [returned,hb,Function.update_of_ne,hi]

theorem returned_initialized (radix : ℕ) (s : MachineState) (hZero : s.indices 30024=0) :
    (returned radix 1 s).pc=address radix 2 ∧
      (returned radix 1 s).indices 30030=s.indices 30020 := by
  simp [returned,nextAddress,hZero]

theorem returned_iteration (radix : ℕ) (s : MachineState) (hZero : s.indices 30024=0) :
    ((returned radix 2 s).pc=if s.indices 3=0 then address radix 3 else address radix 4) ∧
      (returned radix 2 s).indices=s.indices := by
  by_cases ht : s.indices 3=0
  · simp [returned,nextAddress,hZero,ht]
  · have hp : 0<s.indices 3:=Nat.pos_of_ne_zero ht
    simp [returned,nextAddress,hZero,ht,hp]

theorem returned_continuation (radix : ℕ) (s : MachineState) (hZero : s.indices 30024=0) :
    ((returned radix 3 s).pc=if s.indices 30030=0 then address radix 4 else address radix 2) ∧
      (returned radix 3 s).indices=s.indices := by
  by_cases ht : s.indices 30030=0
  · simp [returned,nextAddress,hZero,ht]
  · have hp : 0<s.indices 30030:=Nat.pos_of_ne_zero ht
    simp [returned,nextAddress,hZero,ht,hp]

end NLALargeAnnulusChainProgram
end
