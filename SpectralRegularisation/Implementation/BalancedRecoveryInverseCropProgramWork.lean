module

public import SpectralRegularisation.Implementation.FastMonicDivisionMachineWork
public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.ToomPolynomialRowMachineWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.PolynomialRowProductMachineWork

@[expose] public section

/-! Actual monic remainder followed by a charged compact m-word copy.
Ordinary slots32000=m,32002=Sbase,32004=Bpolybase,32005=N,
32006=fresh arena. N>=m is a caller promise derived from the padded
GCD row. The final source count is m, not the invalid N>m pad-copy input.
Only private metadata and declared output32007/32008 are changed high up.
Generic relocation proofs reuse the author's frozen power-controller
pattern, with zero repeated credit and no foreign proof-body use. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseCropProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def divisionAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .add 1041 32005 32013,.add 1045 32000 32014,
  .add 1040 32004 32013,.add 1044 32002 32013,.add 1047 32006 32013]

def cropAssignments (radix : ℕ) : List Assignment := [
  .literal 32016 (10+67*radix),.mul 32017 1024 32016,
  .add 32007 1026 32017,.add 32017 32000 32014,
  .mul 32017 32017 32015,.add 16 32006 32017,
  .add 0 32000 32013,.add 1 32000 32013,.add 17 32007 32013]

def finishAssignments : List Assignment := [
  .mul 32017 32000 32015,.add 32008 32007 32017,
  .add 16 32007 32013,.add 17 32008 32013]

def blockLengths (radix : ℕ) : List ℕ := [
  (program divisionAssignments).length,
  (NLAFastMonicDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram radix)).length,
  (program (cropAssignments radix)).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program finishAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program divisionAssignments)
  | 1 => call radix 1 2 (NLAFastMonicDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram radix))
  | 2 => call radix 2 3 (program (cropAssignments radix))
  | 3 => call radix 3 4 NLAPolynomialPadCopy.padCopyProgram
  | 4 => call radix 4 5 (program finishAssignments)
  | _ => [.halt]

def rootProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address radix b) result with pc:=address radix next}
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc:=0})

def capacity (m N : ℕ) : ℕ := NLATruncatedReciprocalMachine.workCapacity (m+1) (N-m)
def quotientWork (m N A : ℕ) : ℕ := A+2*(m+1)+2*N
def compactBase (radix m N A : ℕ) : ℕ := quotientWork m N A+(10+67*radix)*capacity m N
def workspaceEnd (radix m N A : ℕ) : ℕ := compactBase radix m N A+2*m
def rootClock (radix m N : ℕ) : ℕ :=
  let P:=capacity m N
  let K:=Nat.clog 2 (max (m+1) (N-m))
  K*(2*NLAToomRootExecution.rootClock radix P+48*P+102)+
    2*NLAToomRootExecution.rootClock radix P+95*P+52*N+11*(N-m)+23*(m+1)+3*K+366+
    19*m+52

theorem block_length (radix b : ℕ) (hb : b < 6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b < 6) :
    rootProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  have hr : b<(List.range 6).length := by simpa using hb
  have h:=congrArg (List.flatMap (block radix)) (List.take_append_drop b (List.range 6)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [rootProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (radix b : ℕ) (hb : b ≤ 6) :
    (beforeBlocks radix b).length=address radix b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 6 := by omega
    have hr : b < (List.range 6).length := by simpa using hb'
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

theorem block_instruction (radix b j : ℕ) (hb : b < 6) (hj : j < (block radix b).length) :
    (rootProgram radix)[address radix b+j]?=(block radix b)[j]? := by
  rw [root_split radix b hb]
  have h:=NLAPolynomialRowProductMachine.getElem_middle
    (beforeBlocks radix b) (block radix b) (afterBlocks radix b) j hj
  simpa only [beforeBlocks_length radix b (by omega)] using h

theorem root_as_call (radix b next : ℕ) (kernel : Program) (hb : b < 6)
    (hBlock : block radix b=call radix b next kernel) :
    rootProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 6)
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
    (hb : b < 6) (hBlock : block radix b=call radix b next (program args))
    (s : MachineState) (hpc : s.pc=address radix b) :
    execute (rootProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    Halted (rootProgram radix) s := by
  have h:=block_instruction radix 5 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

theorem assignment_lengths (radix : ℕ) :
    divisionAssignments.length=8 ∧ (cropAssignments radix).length=9 ∧ finishAssignments.length=4 := by
  simp [divisionAssignments,cropAssignments,finishAssignments]

end NLABalancedRecoveryInverseCropProgram
end
