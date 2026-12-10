module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed charged metadata frontend for coefficient recovery. Ordinary m and
coefficient-error bits b are inputs. Three actual ceil-log kernels compute
the required precision/depth; no supplied logarithm or huge exponent array.
The specification is b'=b+40m+40+clog2(m+1), Q=m+2^23*m*(b'+clog2(2m)+1).
This file gives static code/relocation; ordinary execution is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryDepthProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def firstAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .literal 32016 40,.literal 32017 8388608,.add 105 32000 32014]

def secondAssignments : List Assignment := [
  .add 32011 100 32013,.mul 32018 32000 32016,.add 32018 32018 32016,
  .add 32018 32010 32018,.add 32019 32018 32011,.mul 105 32000 32015]

def thirdAssignments : List Assignment := [
  .add 32011 100 32013,.add 32018 32019 32011,.add 32018 32018 32014,
  .mul 32011 32017 32000,.mul 32018 32011 32018,.add 105 32000 32018]

def finalAssignments : List Assignment := [
  .add 32001 100 32013,.add 32012 103 32013]

def blockLengths : List ℕ := [7,8,7,8,7,8,3,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address (b+1))))

def block : ℕ→Program
  | 0=>call 0 (program firstAssignments)
  | 1=>call 1 NLANaturalCeilLog.ceilLogProgram
  | 2=>call 2 (program secondAssignments)
  | 3=>call 3 NLANaturalCeilLog.ceilLogProgram
  | 4=>call 4 (program thirdAssignments)
  | 5=>call 5 NLANaturalCeilLog.ceilLogProgram
  | 6=>call 6 (program finalAssignments)
  | _=>[.halt]

def depthProgram : Program := (List.range 8).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 8).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap block
def returned (b : ℕ) (s : MachineState) : MachineState := {s with pc:=address (b+1)}
def prepared (b : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  returned b (run args {s with pc:=0})

theorem block_length (b : ℕ) (hb : b<8) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,firstAssignments,
    secondAssignments,thirdAssignments,finalAssignments,NLANaturalCeilLog.ceilLogProgram_length]

theorem program_split (b : ℕ) (hb : b<8) :
    depthProgram=beforeBlocks b++block b++afterBlocks b := by
  have hr : b<(List.range 8).length:=by simpa using hb
  have h:=congrArg (List.flatMap block) (List.take_append_drop b (List.range 8)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [depthProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (b : ℕ) (hb : b≤8) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block,call,blockLengths,
    program_length,firstAssignments,secondAssignments,thirdAssignments,finalAssignments,
    NLANaturalCeilLog.ceilLogProgram_length]

theorem program_at_call (b : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b kernel) :
    depthProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address (b+1))) := by
  rw [program_split b (by omega),hBlock]
  simp only [call,embedProgram,beforeBlocks_length b (by omega)]

theorem execute_call (b : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b kernel) (s result : MachineState) (hpc : s.pc=address b)
    (ticks : ℕ) (he : execute kernel ticks {s with pc:=0}=some result)
    (hh : Halted kernel result) :
    execute depthProgram (ticks+1) s=some (returned b result) := by
  have hs : relocateState (beforeBlocks b).length {s with pc:=0}=s := by
    rw [beforeBlocks_length b (by omega)]
    change {s with pc:=address b+0}=s
    rw [Nat.add_zero,←hpc]
  have hExec:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) ticks {s with pc:=0} result he
  rw [hs,←program_at_call b kernel hb hBlock] at hExec
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address (b+1))) result hh
  rw [←program_at_call b kernel hb hBlock,beforeBlocks_length b (by omega)] at hFetch
  change depthProgram[address b+result.pc]?=some (.copy 0 0 (address (b+1))) at hFetch
  rw [beforeBlocks_length b (by omega)] at hExec
  have jump : execute depthProgram 1 (relocateState (address b) result)=some (returned b result) := by
    simp [execute,step,hFetch,returned,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

theorem prepared_execute (b : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block b=call b (program args)) (s : MachineState) (hpc : s.pc=address b) :
    execute depthProgram (args.length+1) s=some (prepared b args s) := by
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call b (program args) hb hBlock s _ hpc args.length he hh

theorem program_halted (s : MachineState) (hpc : s.pc=address 7) : Halted depthProgram s := by
  change depthProgram[s.pc]?=some .halt
  rw [hpc,program_split 7 (by decide),←beforeBlocks_length 7 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 7) (afterBlocks 7) .halt

theorem depthProgram_length : depthProgram.length=49 := by
  have h:=program_split 7 (by decide)
  rw [h,List.length_append,List.length_append,beforeBlocks_length 7 (by decide)]
  decide

end NLABalancedRecoveryDepthProgram
end
