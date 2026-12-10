module

public import SpectralRegularisation.Implementation.PhaseWeightedCircleWordsWork
public import SpectralRegularisation.Implementation.PhaseWeightedCircleRuntimeWork
public import SpectralRegularisation.Implementation.GeometricCoefficientScalePolynomialWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRadialCircleProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def copyAssignments : List Assignment := [
  .literal 40303 0,.literal 40305 2,.add 0 40300 40303,.add 1 40300 40303,
  .add 16 40301 40303,.add 17 40302 40303]

def weightAssignments : List Assignment := [
  .add 40000 40300 40303,.add 40001 40302 40303,
  .mul 40304 40300 40305,.add 40002 40302 40304]

def blockLengths (k : ℕ) : List ℕ :=
  [7,41,3,17,5,(NLAPhaseWeightedCircleProgram.weightedCircleProgram k).length]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def scaleSetup (k : ℕ) : Program := [
  .indexAdd 15 40302 40303 (address k 2+1),.literal 8 1 (address k 2+2),
  .copy 9 43 (address k 3)]

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program copyAssignments)
  | 1 => call k 1 2 NLAPolynomialPadCopy.padCopyProgram
  | 2 => scaleSetup k
  | 3 => call k 3 4 NLAGeometricCoefficientScaleMachine.scaleProgram
  | 4 => call k 4 5 (program weightAssignments)
  | 5 => (NLAPhaseWeightedCircleProgram.weightedCircleProgram k).map
      (relocateInstruction (address k 5) .halt)
  | _ => []

def radialCircleProgram (k : ℕ) : Program := (List.range 6).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 6).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block k)

def callResult (k next : ℕ) (s : MachineState) : MachineState := {s with pc:=address k next}

def wholeClock (k K A : ℕ) : ℕ := 30*K+50+NLAPhaseWeightedCircleProgram.wholeClock k K A

def wholeEnd (k K A B : ℕ) : ℕ :=
  max (B+2*K) (NLAPhaseWeightedCircleProgram.wholeEnd k K A (B+2*K))

theorem block_length (k b : ℕ) (hb : b<6) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,NLANaturalIndexCode.program_length,
    copyAssignments,weightAssignments,scaleSetup,NLAPolynomialPadCopy.padCopyProgram_length,
    NLAGeometricCoefficientScaleMachine.scaleProgram_length]

theorem program_split (k b : ℕ) (hb : b<6) :
    radialCircleProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [radialCircleProgram,beforeBlocks,afterBlocks,List.range_succ,List.flatMap_append,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<6) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,blockLengths,List.range_succ,block,call,
    NLANaturalIndexCode.program_length,copyAssignments,weightAssignments,scaleSetup,
    NLAPolynomialPadCopy.padCopyProgram_length,NLAGeometricCoefficientScaleMachine.scaleProgram_length]

theorem program_length (k : ℕ) :
    (radialCircleProgram k).length=(NLAPhaseWeightedCircleProgram.weightedCircleProgram k).length+73 := by
  simp [radialCircleProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    copyAssignments,weightAssignments,scaleSetup,NLAPolynomialPadCopy.padCopyProgram_length,
    NLAGeometricCoefficientScaleMachine.scaleProgram_length]
  omega

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block k b=call k b next kernel) :
    radialCircleProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block k b=call k b next kernel) (s result : MachineState)
    (hp : s.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (radialCircleProgram k) (ticks+1) s=some (callResult k next result) := by
  have hstart : relocateState (beforeBlocks k b).length {s with pc:=0}=s := by
    cases s;simp_all only [relocateState,beforeBlocks_length k b hb,Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call k b next kernel hb hBlock] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←program_at_call k b next kernel hb hBlock] at hs
  change (radialCircleProgram k)[(beforeBlocks k b).length+result.pc]?=some (.copy 0 0 (address k next)) at hs
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,callResult,relocateState]

theorem as_circle_embed (k : ℕ) : radialCircleProgram k=
    embedProgram (beforeBlocks k 5) (NLAPhaseWeightedCircleProgram.weightedCircleProgram k) [] .halt := by
  rw [program_split k 5 (by decide)]
  simp [block,afterBlocks,List.range_succ,embedProgram,beforeBlocks_length k 5 (by decide)]

end NLAPhaseRadialCircleProgram
