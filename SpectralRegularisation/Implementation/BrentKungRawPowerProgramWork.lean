module

public import SpectralRegularisation.Implementation.BrentKungModularPowerRateExecutionWork

@[expose] public section

/-! A fixed raw-polynomial frontend computes the modulus degree and monic
normalization, reduces the unrestricted base, then computes the saturation
power. The constant-modulus branch skips both division and powering. -/
noncomputable section
namespace NLABrentKungRawPowerProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs23000=Wcount,23001=vcount,23002=Wbase,23003=vbase,23004=arena. -/
def initialAssignments : List Assignment := [
 .literal 7 0,.literal 23100 1,.literal 23101 2,
 .mul 23102 23000 23101,.add 23102 23004 23102,
 .mul 0 23000 23101,.add 15 23002 7,.add 16 23004 7]
def normalizationAssignments : List Assignment := [
 .literal 7 0,.add 0 23000 7,.add 15 23004 7]
def geometryAssignments (radix : ℕ) : List Assignment := [
 .literal 7 0,.literal 23100 1,.literal 23101 2,
 .add 23103 1 7,.add 23104 23103 23100,
 .mul 23105 23103 23101,.add 23105 23102 23105,
 .add 23106 23000 23001,.add 23106 23106 23100,
 .literal 23107 (134*radix+24),.mul 23108 23106 23107,.add 23108 23105 23108,
 .literal 23109 (335*radix+58),.mul 23110 23103 23109,.add 23110 23108 23110]
def remainderAssignments : List Assignment := [
 .literal 7 0,.add 2300 23001 7,.add 2301 23104 7,.add 2302 23003 7,
 .add 2303 23004 7,.add 2304 23105 7,.add 2305 23103 7,.add 2306 23102 7]
def powerAssignments : List Assignment := [
 .literal 7 0,.add 22000 23103 7,.add 22001 23104 7,.add 22002 23102 7,
 .add 22003 23004 7,.add 22004 23108 7]
def returnAssignments : List Assignment := [
 .literal 7 0,.add 0 23103 7,.add 16 23108 7,.add 17 23110 7,.add 18 23004 7,.add 19 23104 7]

def blockLengths (radix : ℕ) : List ℕ := [
 (program initialAssignments).length,copyWordsProgram.length,(program normalizationAssignments).length,
 NLAPolynomialNormalization.normalizationProgram.length,(program (geometryAssignments radix)).length,1,
 (program remainderAssignments).length,(NLAPolynomialRemainderNodeProgram.nodeProgram radix).length,
 (program powerAssignments).length,(NLABrentKungModularPowerProgram.powerProgram radix).length,
 (program returnAssignments).length,1]
def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
 | 0 => call radix 0 1 (program initialAssignments)
 | 1 => call radix 1 2 copyWordsProgram
 | 2 => call radix 2 3 (program normalizationAssignments)
 | 3 => call radix 3 4 NLAPolynomialNormalization.normalizationProgram
 | 4 => call radix 4 5 (program (geometryAssignments radix))
 | 5 => [.indexBranchLT 7 23103 (address radix 6) (address radix 10)]
 | 6 => call radix 6 7 (program remainderAssignments)
 | 7 => call radix 7 8 (NLAPolynomialRemainderNodeProgram.nodeProgram radix)
 | 8 => call radix 8 9 (program powerAssignments)
 | 9 => call radix 9 10 (NLABrentKungModularPowerProgram.powerProgram radix)
 | 10 => call radix 10 11 (program returnAssignments)
 | _ => [.halt]
def rawPowerProgram (radix : ℕ) : Program := (List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult radix b next (run args {s with pc := 0})
def guardState (radix : ℕ) (s : MachineState) : MachineState :=
 {s with pc := if s.indices 7 < s.indices 23103 then address radix 6 else address radix 10}

theorem block_length (k b : ℕ) (hb : b < 12) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,program_length,NLAPolynomialNormalization.normalizationProgram_length]

theorem root_split (k b : ℕ) (hb : b < 12) :
    rawPowerProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [rawPowerProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 12) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (k b next : ℕ) (kernel : Program) (hb : b < 12)
    (hBlock : block k b=call k b next kernel) :
    rawPowerProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [root_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 12)
    (hBlock : block k b=call k b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address k b) (steps : ℕ)
    (he : execute kernel steps {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (rawPowerProgram k) (steps+1) initial=some (callResult k b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks k b).length source=initial := by
    rw [beforeBlocks_length k b hb]
    change {initial with pc := address k b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  rw [←root_at_call k b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←root_at_call k b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length k b hb] using
    NLAToomDFSController.copy_self_execute (rawPowerProgram k)
      (relocateState (beforeBlocks k b).length result) (address k next) hFetch

theorem guard_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
 execute (rawPowerProgram radix) 1 s=some (guardState radix s) := by
 have hFetch : (rawPowerProgram radix)[address radix 5]?=
   some (.indexBranchLT 7 23103 (address radix 6) (address radix 10)) := by
   rw [root_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
   simpa only [block,List.append_assoc,List.singleton_append] using
     instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5)
       (.indexBranchLT 7 23103 (address radix 6) (address radix 10))
 simp [execute,step,hpc,hFetch,guardState]

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 11) :
 Halted (rawPowerProgram radix) s := by
 change (rawPowerProgram radix)[s.pc]?=some .halt
 rw [hpc,root_split radix 11 (by decide),←beforeBlocks_length radix 11 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks radix 11) (afterBlocks radix 11) .halt

end NLABrentKungRawPowerProgram
