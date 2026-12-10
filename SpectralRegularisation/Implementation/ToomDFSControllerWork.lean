module

/- Fixed program for shared-call-site depth-first Toom multiplication. -/
public import SpectralRegularisation.Implementation.ToomNodeLayoutWork
public import SpectralRegularisation.Implementation.ToomPreparedEvaluationWork
public import SpectralRegularisation.Implementation.ToomInterpolationProgramWork
public import SpectralRegularisation.Implementation.FixedNaturalQuotientWork
public import SpectralRegularisation.Implementation.NaturalStackFramesWork
public import SpectralRegularisation.Implementation.NaturalFrameMarshallingWork
public import SpectralRegularisation.Implementation.ComplexScalarProductWork

@[expose] public section

noncomputable section

namespace NLAToomDFSController

open DeterministicSpectralRegularisation NLANaturalIndexCode

def nodeCount (k : ℕ) : ℕ := 2*k-1

/-- All sizes are compile-time functions of the one fixed radix. -/
def blockLengths (k : ℕ) : List ℕ :=
  let N := nodeCount k
  [4,8,22,61*N+8,61*N+8,1,7,12,7,12,5,3,11,6,1,6,68,5,7,21,9,12,2,5,
    37*(N*N)+23,8,17,1]

def address (k block : ℕ) : ℕ := ((blockLengths k).take block).sum

def childCopyAssignments (second : Bool) : List Assignment := [
  .literal 7 0, .literal 60 2, .mul 0 66 60, .mul 15 0 65,
  .add 15 (if second then 72 else 71) 15,
  .add 16 75 (if second then 0 else 7)]

def activateAssignments : List Assignment := [
  .literal 7 0, .add 1000 5 7, .add 1001 75 7, .add 64 66 7, .add 1002 1002 116]

def returnAssignments : List Assignment := [
  .literal 7 0, .literal 60 4, .mul 61 64 60, .add 1003 1001 61, .add 5 1000 7]

def restoreAssignments : List Assignment := [
  .literal 7 0, .add 1000 5 7, .literal 60 32, .mul 61 64 60,
  .sub 1001 1001 61, .sub 1002 1002 116]

def productCopyAssignments : List Assignment := [
  .literal 7 0, .literal 60 2, .mul 61 66 60, .sub 61 61 116,
  .mul 0 61 60, .mul 15 0 65, .add 16 73 15, .add 15 1003 7]

def interpolationAssignments : List Assignment := [
  .literal 7 0, .add 12 66 7, .add 34 73 7, .add 36 70 7]

def leafAssignments : List Assignment := [
  .literal 7 0, .literal 60 2, .add 16 1001 7, .mul 61 64 60,
  .add 17 1001 61, .mul 61 61 60, .add 18 1001 61]

/-- A halt is replaced by a charged one-step copy-self jump to a fixed label.
    No instruction reads a program counter or takes a register-valued target. -/
def call (k block next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k block) (.copy 0 0 (address k next)))

/-- There is exactly one recursive call site (block13). Rank65 is saved data,
    not a return label. All children return to the same block14 handler. -/
def block (k : ℕ) : ℕ → Program
  | 0 => [.indexLiteral 116 1 1, .indexLiteral 117 2 2,
      .indexLiteral 119 (nodeCount k) 3, .indexBranchLT 64 117 (address k 25) (address k 1)]
  | 1 => call k 1 2 (NLAFixedNaturalQuotient.quotientProgram k)
  | 2 => call k 2 3 (program NLAToomNodeLayout.layoutAssignments)
  | 3 => call k 3 4 (NLAToomPreparedEvaluation.preparedEvaluationProgram k false)
  | 4 => call k 4 5 (NLAToomPreparedEvaluation.preparedEvaluationProgram k true)
  | 5 => [.indexBranchLT 65 119 (address k 6) (address k 23)]
  | 6 => call k 6 7 (program (childCopyAssignments false))
  | 7 => call k 7 8 copyWordsProgram
  | 8 => call k 8 9 (program (childCopyAssignments true))
  | 9 => call k 9 10 copyWordsProgram
  | 10 => call k 10 11 (NLANaturalFrameMarshalling.metadataCopyProgram 3 64 8)
  | 11 => call k 11 12 (program [.literal 7 0, .add 5 1000 7])
  | 12 => call k 12 13 (NLANaturalStackFrames.pushProgram 3)
  | 13 => call k 13 0 (program activateAssignments)
  | 14 => [.indexBranchLT 1002 116 (address k 27) (address k 15)]
  | 15 => call k 15 16 (program returnAssignments)
  | 16 => call k 16 17 (NLANaturalStackFrames.popProgram 3)
  | 17 => call k 17 18 (NLANaturalFrameMarshalling.metadataCopyProgram 3 8 64)
  | 18 => call k 18 19 (program restoreAssignments)
  | 19 => call k 19 20 (program NLAToomNodeLayout.addressAssignments)
  | 20 => call k 20 21 (program productCopyAssignments)
  | 21 => call k 21 22 copyWordsProgram
  | 22 => call k 22 5 (program [.add 65 65 116])
  | 23 => call k 23 24 (program interpolationAssignments)
  | 24 => call k 24 14 (NLAToomInterpolationProgram.interpolationProgram k)
  | 25 => call k 25 26 (program leafAssignments)
  | 26 => call k 26 14 NLAComplexScalarProduct.scalarProductProgram
  | _ => [.halt]

def controller (k : ℕ) : Program := (List.range 28).flatMap (block k)

theorem block_length (k b : ℕ) (hb : b < 28) :
    (block k b).length = (blockLengths k).getD b 0 := by
  interval_cases b <;>
    simp [block,blockLengths,call,program_length,childCopyAssignments,
      activateAssignments,returnAssignments,restoreAssignments,productCopyAssignments,
      interpolationAssignments,leafAssignments,NLAFixedNaturalQuotient.quotientProgram_length,
      NLAToomNodeLayout.layoutAssignments_length,NLAToomNodeLayout.addressAssignments_length,
      NLAToomPreparedEvaluation.preparedEvaluationProgram_length,
      NLANaturalFrameMarshalling.metadataCopyProgram_length,NLANaturalStackFrames.pushProgram_length,
      NLANaturalStackFrames.popProgram_length,NLAToomInterpolationProgram.interpolationProgram_length,
      NLAComplexScalarProduct.scalarProductProgram_length,copyWordsProgram_length,nodeCount]

def beforeBlocks (k b : ℕ) : Program := ((List.range 28).take b).flatMap (block k)
def afterBlocks (k b : ℕ) : Program := ((List.range 28).drop (b+1)).flatMap (block k)

theorem controller_split (k b : ℕ) (hb : b < 28) :
    controller k = beforeBlocks k b ++ block k b ++ afterBlocks k b := by
  interval_cases b <;> simp [controller,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b < 28) :
    (beforeBlocks k b).length = address k b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem controller_at_call (k b next : ℕ) (kernel : Program) (hb : b < 28)
    (hBlock : block k b = call k b next kernel) :
    controller k = embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [controller_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

def entryReady (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc := if s.indices 64 < 2 then address k 25 else address k 1
          indices := Function.update (Function.update (Function.update s.indices 116 1) 117 2)
            119 (nodeCount k)}

theorem entry_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (controller k) 4 s = some (entryReady k s) := by
  rw [controller_split k 0 (by decide)]
  simp [beforeBlocks,block,execute,step,hpc,entryReady]

def jumpState (s : MachineState) (target : ℕ) : MachineState := {s with pc := target}

theorem copy_self_execute (p : Program) (s : MachineState) (target : ℕ)
    (hFetch : p[s.pc]? = some (.copy 0 0 target)) :
    execute p 1 s = some (jumpState s target) := by
  simp [execute,step,hFetch,jumpState]

end NLAToomDFSController
