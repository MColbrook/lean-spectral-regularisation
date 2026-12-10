module

public import SpectralRegularisation.Implementation.BrentKungModularProductCallerWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.PolynomialRowProductMachineWork

@[expose] public section

/-! A fixed ordinary-input controller for X^(2^K) modulo a degree-m polynomial,
then the one-word addition producing 1+X^(2^K) modulo that polynomial.
Only K modular squares are called. The code contains no N-length array,
quotient-halving loop, supplied residue or execution trace. Functional/clock
induction is proved separately from this static control module.
The block relocation pattern reuses the author's checked outer-GCD pattern,
with zero repeated credit for its underlying generic execution lemmas. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def initialAssignments (radix : ℕ) : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .literal 32017 (335*radix+52),.add 32004 32013 32013,
  .add 32005 32003 32013,.mul 32006 32000 32015,
  .add 32007 32005 32006,.mul 32019 32017 32000,
  .add 32018 32007 32019,.add 0 32006 32013,
  .add 16 32005 32013,.add 32016 32005 32015]

def initialXProgram : Program := [.literal 0 1 1,.write 32016 0 2,.halt]

def squareAssignments : List Assignment := [
  .add 2500 32000 32013,.add 2501 32005 32013,
  .add 2502 32005 32013,.add 2503 32002 32013,
  .add 2504 32005 32013,.add 2505 32007 32013]

def constantProgram : Program := [
  .read 0 32005 1,.literal 1 1 2,.add 0 0 1 3,.write 32005 0 4,.halt]

def returnAssignments : List Assignment := [
  .add 0 32000 32013,.add 16 32005 32013,.add 17 32018 32013]

def blockLengths (radix : ℕ) : List ℕ := [
  (program (initialAssignments radix)).length,NLAZeroWordArray.zeroProgram.length,
  initialXProgram.length,1,(program squareAssignments).length,
  (NLABrentKungModularProductProgram.modularProductProgram radix).length,1,
  constantProgram.length,(program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program (initialAssignments radix))
  | 1 => call radix 1 2 NLAZeroWordArray.zeroProgram
  | 2 => call radix 2 3 initialXProgram
  | 3 => [.indexBranchLT 32004 32001 (address radix 4) (address radix 7)]
  | 4 => call radix 4 5 (program squareAssignments)
  | 5 => call radix 5 6 (NLABrentKungModularProductProgram.modularProductProgram radix)
  | 6 => [.indexAdd 32004 32004 32014 (address radix 3)]
  | 7 => call radix 7 8 constantProgram
  | 8 => call radix 8 9 (program returnAssignments)
  | _ => [.halt]

def rootProgram (radix : ℕ) : Program := (List.range 10).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program := ((List.range 10).take b).flatMap (block radix)

def afterBlocks (radix b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address radix b) result with pc:=address radix next}

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc:=0})

def workspaceEnd (radix m B : ℕ) : ℕ := B+(335*radix+54)*m

def rootClock (radix m K : ℕ) : ℕ :=
  K*(NLABrentKungModularProductProgram.productClock radix m+10)+8*m+33

theorem block_length (radix b : ℕ) (hb : b < 10) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b < 10) :
    rootProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  have hr : b<(List.range 10).length := by simpa using hb
  have h:=congrArg (List.flatMap (block radix)) (List.take_append_drop b (List.range 10)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [rootProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (radix b : ℕ) (hb : b ≤ 10) :
    (beforeBlocks radix b).length=address radix b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 10 := by omega
    have hr : b < (List.range 10).length := by simpa using hb'
    have hl : b < (blockLengths radix).length := by simpa [blockLengths] using hb'
    have prev:=ih (by omega)
    have len:=block_length radix b hb'
    simp only [beforeBlocks,List.take_succ_eq_append_getElem hr,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.getElem_range]
    change (beforeBlocks radix b).length+(block radix b).length=address radix (b+1)
    rw [prev,len]
    change ((blockLengths radix).take b).sum+(blockLengths radix).getD b 0=
      ((blockLengths radix).take (b+1)).sum
    rw [List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getD_eq_getElem (blockLengths radix) 0 hl]

theorem block_instruction (radix b j : ℕ) (hb : b < 10) (hj : j < (block radix b).length) :
    (rootProgram radix)[address radix b+j]?=(block radix b)[j]? := by
  rw [root_split radix b hb]
  have h:=NLAPolynomialRowProductMachine.getElem_middle
    (beforeBlocks radix b) (block radix b) (afterBlocks radix b) j hj
  simpa only [beforeBlocks_length radix b (by omega)] using h

theorem root_as_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b=call radix b next kernel) :
    rootProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b=call radix b next kernel) (s result : MachineState)
    (hpc : s.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (rootProgram radix) (ticks+1) s=some (callResult radix b next result) := by
  have hs : relocateState (beforeBlocks radix b).length {s with pc:=0}=s := by
    rw [beforeBlocks_length radix b (by omega)]
    change {s with pc:=address radix b+0}=s
    rw [Nat.add_zero,←hpc]
  have hExec:=embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks {s with pc:=0} result he
  rw [hs,←root_as_call radix b next kernel hb hBlock] at hExec
  have hFetch:=embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←root_as_call radix b next kernel hb hBlock,beforeBlocks_length radix b (by omega)] at hFetch
  rw [beforeBlocks_length radix b (by omega)] at hExec
  have jump : execute (rootProgram radix) 1 (relocateState (address radix b) result)=
      some (callResult radix b next result) := by
    simp [execute,step,hFetch,callResult]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

theorem prepared_execute (radix b next : ℕ) (args : List Assignment)
    (hb : b < 10) (hBlock : block radix b=call radix b next (program args))
    (s : MachineState) (hpc : s.pc=address radix b) :
    execute (rootProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem guard_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 3) :
    execute (rootProgram radix) 1 s=some
      {s with pc:=if s.indices 32004<s.indices 32001 then address radix 4 else address radix 7} := by
  have h:=block_instruction radix 3 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h]

theorem increment_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 6)
    (hOne : s.indices 32014=1) :
    execute (rootProgram radix) 1 s=some
      {s with pc:=address radix 3,indices:=Function.update s.indices 32004 (s.indices 32004+1)} := by
  have h:=block_instruction radix 6 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hOne]

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 9) :
    Halted (rootProgram radix) s := by
  have h:=block_instruction radix 9 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

end NLADyadicRecoveryPowerProgram
end
