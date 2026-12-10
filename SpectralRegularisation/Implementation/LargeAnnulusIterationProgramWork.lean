module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedUniformProgramWork
public import SpectralRegularisation.Implementation.LargeAnnulusPreparationWork
public import SpectralRegularisation.Implementation.ThreeShellCentreMachineWork

@[expose] public section

/-! One fixed three-query large-degree iteration. The existing small
controller's relocation/caller proof architecture is reused with attribution
to SmallAnnulusProgramWork. Each positive query tag returns immediately;
three zero tags run the computed squared-endpoint preparation and existing
seventeen-step centre calculation, then return the derived conservative
radius r0/100 in real12. The exact centre is preserved. This file proves static control and
charged call composition, not the ordinary-input geometric endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusIterationProgram
open DeterministicSpectralRegularisation NLAAnnulusCountNormalizedUniformProgram
  NLALargeAnnulusPreparation NLAThreeShellCentreMachine

def coarseRadiusProgram : Program := [.literal 21 100 1,.div 12 4702 21 2,.halt]

def coarseRadiusState (s : MachineState) : MachineState :=
  let f:=Function.update s.registers 21 100
  {s with pc:=2,registers:=Function.update f 12 (s.registers 4702/100)}

def blockLengths (radix : ℕ) : List ℕ := [
  (uniformProgram radix).length,14,(uniformProgram radix).length,
  12,(uniformProgram radix).length,23,18,3,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def returnInstruction (radix b : ℕ) : Instruction :=
  if b=0 ∨ b=2 ∨ b=4 then .indexBranchLT 4609 3 (address radix 8) (address radix (b+1))
  else .copy 0 0 (address radix (b+1))

def call (radix b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (returnInstruction radix b))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 (uniformProgram radix)
  | 1 => call radix 1 realOffsetProgram
  | 2 => call radix 2 (uniformProgram radix)
  | 3 => call radix 3 imaginaryOffsetProgram
  | 4 => call radix 4 (uniformProgram radix)
  | 5 => call radix 5 squarePreparationProgram
  | 6 => call radix 6 centreProgram
  | 7 => call radix 7 coarseRadiusProgram
  | _ => [.halt]

def iterationProgram (radix : ℕ) : Program:=(List.range 9).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program:=((List.range 9).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program:=((List.range 9).drop (b+1)).flatMap (block radix)

def nextAddress (radix b : ℕ) (s : MachineState) : ℕ :=
  if b=0 ∨ b=2 ∨ b=4 then
    if s.indices 4609<s.indices 3 then address radix 8 else address radix (b+1)
  else address radix (b+1)

def returned (radix b : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=nextAddress radix b s}

theorem coarseRadius_execute (s : MachineState) (hpc : s.pc=0) :
    execute coarseRadiusProgram 2 s=some (coarseRadiusState s) ∧
      Halted coarseRadiusProgram (coarseRadiusState s) := by
  constructor
  · simp [execute,step,coarseRadiusProgram,coarseRadiusState,hpc]
  · rfl

theorem coarseRadius_values (s : MachineState) :
    (coarseRadiusState s).registers 12=s.registers 4702/100 ∧
      (coarseRadiusState s).registers 10=s.registers 10 ∧
      (coarseRadiusState s).registers 11=s.registers 11 ∧
      (coarseRadiusState s).memory=s.memory ∧ (coarseRadiusState s).indices=s.indices := by
  simp [coarseRadiusState]

theorem coarseRadius_frames (s : MachineState) (i : ℕ) (h12 : i≠12) (h21 : i≠21) :
    (coarseRadiusState s).registers i=s.registers i := by
  simp [coarseRadiusState,Function.update_of_ne,h12,h21]

theorem block_length (radix b : ℕ) (hb : b<9) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,preparation_lengths.1,
    preparation_lengths.2.1,preparation_lengths.2.2,centreProgram_length,coarseRadiusProgram]

theorem program_split (radix b : ℕ) (hb : b<9) :
    iterationProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [iterationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<9) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem program_at_call (radix b : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block radix b=call radix b kernel) :
    iterationProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (returnInstruction radix b) := by
  rw [program_split radix b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b : ℕ) (kernel : Program) (hb : b<8)
    (hBlock : block radix b=call radix b kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (iterationProgram radix) (ticks+1) initial=some (returned radix b result) := by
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
  change (iterationProgram radix)[(beforeBlocks radix b).length+result.pc]?=
    some (returnInstruction radix b) at hFetch
  have hReturn : execute (iterationProgram radix) 1 (relocateState (beforeBlocks radix b).length result)=
      some (returned radix b result) := by
    by_cases hBranch : b=0 ∨ b=2 ∨ b=4 <;>
      by_cases hLt : result.indices 4609<result.indices 3 <;>
      simp [execute,step,hFetch,returned,nextAddress,relocateState,returnInstruction,hBranch,hLt]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem returned_thin (radix b : ℕ) (hb : b=0 ∨ b=2 ∨ b=4) (s : MachineState)
    (hZero : s.indices 4609=0) (hThin : s.indices 3=0) :
    (returned radix b s).pc=address radix (b+1) := by
  simp [returned,nextAddress,hb,hZero,hThin]

theorem returned_positive (radix b : ℕ) (hb : b=0 ∨ b=2 ∨ b=4) (s : MachineState)
    (hZero : s.indices 4609=0) (hPositive : 0<s.indices 3) :
    (returned radix b s).pc=address radix 8 := by
  simp [returned,nextAddress,hb,hZero,hPositive]

theorem returned_sequential (radix b : ℕ) (hb : ¬(b=0 ∨ b=2 ∨ b=4)) (s : MachineState) :
    (returned radix b s).pc=address radix (b+1) := by
  simp [returned,nextAddress,hb]

theorem program_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 8) :
    Halted (iterationProgram radix) s := by
  change (iterationProgram radix)[s.pc]?=some .halt
  rw [hpc,program_split radix 8 (by decide),←beforeBlocks_length radix 8 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 8) (afterBlocks radix 8) .halt

theorem iterationProgram_length (radix : ℕ) : (iterationProgram radix).length=address radix 8+1 := by
  rw [program_split radix 8 (by decide)]
  have hAfter : afterBlocks radix 8=[]:=rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 8 (by decide)]
  rfl

theorem iterationProgram_size (radix : ℕ) : (iterationProgram radix).length=
    3*(uniformProgram radix).length+71 := by
  rw [iterationProgram_length]
  simp [address,blockLengths] <;> omega

end NLALargeAnnulusIterationProgram
end
