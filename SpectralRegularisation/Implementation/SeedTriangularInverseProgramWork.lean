module

public import SpectralRegularisation.Implementation.RootCubicInverseClientWork
public import SpectralRegularisation.Implementation.RootSeedInverseWorkspaceBoundsWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! One fixed allocated ordinary inverse wrapper. Scheme parameters and the
kernel precede all runtime inputs. Output91083 starts at frontier31; its
new frontier includes the existing checked polynomial workspace cap. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularInverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def saveAssignments (q R : ℕ) : List Assignment := [
  .literal 100090 0,.literal 100091 1,.literal 100092 2,
  .literal 100094 (NLARootSeedInverseWorkspace.workspaceCoefficient q R),
  .add 100000 0 100090,.add 100001 91082 100090,
  .add 100002 31 100090,.add 100003 31 100090,
  .mul 100007 100000 100000,.mul 100009 100092 100007,
  .add 100008 100000 100091,.mul 100010 100008 100008,
  .mul 100011 100094 100010,.add 100005 100003 100009,.add 100006 100005 100011,
  .add 100500 0 100090,.add 100545 4500 100090]++
  (List.range 21).map (fun j=>Assignment.add (100515+j) (15+j) 100090)

def abiAssignments : List Assignment := [
  .add 1300 100000 100090,.add 1301 100001 100090,.add 1302 100003 100090]

def restoreAssignments : List Assignment := [
  .add 0 100500 100090,.add 4500 100545 100090]++
  (List.range 21).map (fun j=>Assignment.add (15+j) (100515+j) 100090)

def publishAssignments : List Assignment := [
  .add 31 100006 100090,.add 91083 100003 100090]

def blockLengths (kernel : Program) : List ℕ := [39,4,kernel.length,24,3,1]

def address (kernel : Program) (b : ℕ) : ℕ := ((blockLengths kernel).take b).sum

def call (kernel : Program) (b next : ℕ) (p : Program) : Program :=
  p.map (relocateInstruction (address kernel b) (.copy 0 0 (address kernel next)))

def block (q R : ℕ) (kernel : Program) : ℕ → Program
  | 0 => call kernel 0 1 (program (saveAssignments q R))
  | 1 => call kernel 1 2 (program abiAssignments)
  | 2 => call kernel 2 3 kernel
  | 3 => call kernel 3 4 (program restoreAssignments)
  | 4 => call kernel 4 5 (program publishAssignments)
  | _ => [.halt]

def inverseProgram (q R : ℕ) (kernel : Program) : Program :=
  (List.range 6).flatMap (block q R kernel)

def beforeBlocks (q R : ℕ) (kernel : Program) (b : ℕ) : Program :=
  ((List.range 6).take b).flatMap (block q R kernel)

def afterBlocks (q R : ℕ) (kernel : Program) (b : ℕ) : Program :=
  ((List.range 6).drop (b+1)).flatMap (block q R kernel)

def callResult (kernel : Program) (b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address kernel b) s with pc:=address kernel next}

theorem save_length (q R : ℕ) : (saveAssignments q R).length=38 := rfl

theorem restore_length : restoreAssignments.length=23 := rfl

theorem block_length (q R : ℕ) (kernel : Program) (b : ℕ) (hb : b < 6) :
    (block q R kernel b).length=(blockLengths kernel).getD b 0 := by
  interval_cases b <;>
    simp [block,call,blockLengths,NLANaturalIndexCode.program_length,save_length,restore_length,abiAssignments,publishAssignments]

theorem program_length (q R : ℕ) (kernel : Program) :
    (inverseProgram q R kernel).length=kernel.length+71 := by
  simp [inverseProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    save_length,restore_length,abiAssignments,publishAssignments]
  omega

theorem program_split (q R : ℕ) (kernel : Program) (b : ℕ) (hb : b < 6) :
    inverseProgram q R kernel=beforeBlocks q R kernel b++block q R kernel b++afterBlocks q R kernel b := by
  interval_cases b <;> simp [inverseProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (q R : ℕ) (kernel : Program) (b : ℕ) (hb : b < 6) :
    (beforeBlocks q R kernel b).length=address kernel b := by
  have hl : (List.range 6).map (fun i=>(block q R kernel i).length)=blockLengths kernel := by
    simp [List.range_succ,block,call,NLANaturalIndexCode.program_length,save_length,restore_length,abiAssignments,publishAssignments,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hl]

theorem program_at_call (q R : ℕ) (kernel : Program) (b next : ℕ) (p : Program)
    (hb : b < 6) (hBlock : block q R kernel b=call kernel b next p) :
    inverseProgram q R kernel=embedProgram (beforeBlocks q R kernel b) p
      (afterBlocks q R kernel b) (.copy 0 0 (address kernel next)) := by
  rw [program_split q R kernel b hb,hBlock]
  simp only [embedProgram,call,beforeBlocks_length q R kernel b hb]

theorem execute_call (q R : ℕ) (kernel : Program) (b next : ℕ) (p : Program)
    (hb : b < 6) (hBlock : block q R kernel b=call kernel b next p)
    (s result : MachineState) (hp : s.pc=address kernel b) (ticks : ℕ)
    (he : execute p ticks {s with pc:=0}=some result) (hh : Halted p result) :
    execute (inverseProgram q R kernel) (ticks+1) s=some (callResult kernel b next result) := by
  have hstart : relocateState (beforeBlocks q R kernel b).length {s with pc:=0}=s := by
    change {s with pc:=(beforeBlocks q R kernel b).length+0}=s
    rw [beforeBlocks_length q R kernel b hb,Nat.add_zero,←hp]
  have hembed:=embedProgram_execute (beforeBlocks q R kernel b) p
    (afterBlocks q R kernel b) (.copy 0 0 (address kernel next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call q R kernel b next p hb hBlock] at hembed
  have htarget:=embedProgram_halt_target (beforeBlocks q R kernel b) p
    (afterBlocks q R kernel b) (.copy 0 0 (address kernel next)) result hh
  rw [←program_at_call q R kernel b next p hb hBlock,beforeBlocks_length q R kernel b hb] at htarget
  change (inverseProgram q R kernel)[address kernel b+result.pc]?=some (.copy 0 0 (address kernel next)) at htarget
  have hjump : execute (inverseProgram q R kernel) 1 (relocateState (address kernel b) result)=
      some (callResult kernel b next result) := by
    simp [execute,step,htarget,callResult,relocateState]
  exact NLAScalarTrialSelector.execute_trans _ _ _ s (relocateState (address kernel b) result) _
    (by simpa only [beforeBlocks_length q R kernel b hb] using hembed) hjump

theorem halt_address (kernel : Program) : address kernel 5=kernel.length+70 := by
  simp [address,blockLengths]
  omega

theorem program_halted (q R : ℕ) (kernel : Program) (s : MachineState)
    (hp : s.pc=address kernel 5) : Halted (inverseProgram q R kernel) s := by
  rw [Halted,hp,program_split q R kernel 5 (by decide),←beforeBlocks_length q R kernel 5 (by decide)]
  simp [block]

end NLASeedTriangularInverseProgram
end
