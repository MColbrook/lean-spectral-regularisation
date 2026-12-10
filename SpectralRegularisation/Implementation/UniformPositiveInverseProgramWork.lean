module

public import SpectralRegularisation.Implementation.PositiveInverseLayoutWork
public import SpectralRegularisation.Implementation.ComplexScalarInverseWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAUniformPositiveInverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAPositiveInverseLayout

/-! Fixed16-block DFS controller. A kernel's lower control
registers may change; persistent n/stage/d1100..1102 and arena/cursor/depth1200..1202
are protected by every matrix-root call. Full recursive execution is proved
in PositiveInverseRecursiveWork; standalone/caller contracts are in
PositiveInverseBackendWork. -/

def slotAssignments (target offset : ℕ) : List Assignment := [
  .literal 1072 offset,.mul 1072 1072 1070,.add target 1200 1072]

def dimensionAssignments (parentStride : Bool) : List Assignment := [
  .add 0 1102 1110,.add 20 (if parentStride then 1100 else 1102) 1110,
  .add 66 1102 1110]

def gatherSources (row column target : ℕ) : List Program := [
  program (dimensionAssignments true),blockAddressProgram 16 1200 1100 0 row column,
  program (slotAssignments 17 target),NLAMatrixBlockGather.blockGatherProgram]

def copySlotsSources (source target : ℕ) : List Program := [
  program (dimensionAssignments false++slotAssignments 16 source++slotAssignments 17 target),
  NLAMatrixBlockGather.blockGatherProgram]

def childPointerAssignments (q R target : ℕ) : List Assignment := [
  .literal 1072 (arenaCoefficient q R),.mul 1072 1072 1070,.add target 1200 1072]

def copyChildInputSources (q R source : ℕ) : List Program := [
  program (dimensionAssignments false++slotAssignments 16 source++childPointerAssignments q R 17),
  NLAMatrixBlockGather.blockGatherProgram]

def copyChildOutputSources (target : ℕ) : List Program := [
  program (dimensionAssignments false++[.add 16 1203 1110]++slotAssignments 17 target),
  NLAMatrixBlockGather.blockGatherProgram]

def matrixArguments (left right : ℕ) : List Assignment :=
  [.add 1004 1102 1110]++slotAssignments 1005 left++slotAssignments 1006 right++slotAssignments 1007 28

def productSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (left right : ℕ) : List Program :=
  [program (matrixArguments left right),NLAUniformMatrixRoot.rootProgram scheme]

def productAndStoreSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (left right target : ℕ) : List Program := productSources scheme left right++copySlotsSources 28 target

def weightedSources (source target : ℕ) (weight : ℚ) : List Program := [
  program (dimensionAssignments false++slotAssignments 16 source++slotAssignments 17 target),
  [.literal 8 weight 1,.halt],NLARealWeightedBlockAxpy.blockAxpyProgram]

def outputAccumulateSources (source row column : ℕ) (weight : ℚ) : List Program := [
  program (dimensionAssignments true++slotAssignments 16 source),
  blockAddressProgram 17 1200 1100 2 row column,
  [.literal 8 weight 1,.halt],NLARealWeightedBlockAxpy.blockAxpyProgram]

def zeroOutputSources : List Program := [
  program ([.mul 0 1070 1112]++slotAssignments 16 2),NLAMemoryZero.zeroProgram]

def quotientSetup : List Assignment := [.add 64 1100 1110]
def internalSetup : List Assignment := [
  .add 1102 66 1110,.literal 1101 0,.mul 1070 1100 1100]

def activateAssignments (q R : ℕ) : List Assignment := [
  .add 1201 5 1110]++childPointerAssignments q R 1200++[
  .add 1202 1202 1111,.add 1100 1102 1110]

def pushSources (q R : ℕ) : List Program := [
  program [.add 5 1201 1110],
  NLANaturalFrameMarshalling.metadataCopyProgram 3 1100 8,
  NLANaturalStackFrames.pushProgram 3,program (activateAssignments q R)]

def captureAssignments : List Assignment := [
  .mul 1070 1100 1100,.mul 1072 1070 1112,.add 1203 1200 1072,.add 5 1201 1110]

def restoreAssignments (q R : ℕ) : List Assignment := [
  .add 1201 5 1110,.mul 1070 1100 1100,
  .literal 1072 (arenaCoefficient q R),.mul 1072 1072 1070,
  .sub 1200 1200 1072,.sub 1202 1202 1111]

def popSources (q R : ℕ) : List Program := [
  program captureAssignments,NLANaturalStackFrames.popProgram 3,
  NLANaturalFrameMarshalling.metadataCopyProgram 3 8 1100,program (restoreAssignments q R)]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ → List Program
  | 1 => [program quotientSetup,NLAFixedNaturalQuotient.quotientProgram 2,program internalSetup]
  | 2 => gatherSources 0 0 4++gatherSources 0 1 6++gatherSources 1 0 8++gatherSources 1 1 10
  | 3 => copyChildInputSources q R 4
  | 4 => pushSources q R
  | 6 => popSources q R
  | 8 => copyChildOutputSources 12
  | 9 => productAndStoreSources scheme 12 6 14++productAndStoreSources scheme 8 12 16++
      productSources scheme 16 6++copySlotsSources 10 18++weightedSources 28 18 (-1)
  | 10 => copyChildInputSources q R 18++[program [.literal 1101 1]]
  | 11 => copyChildOutputSources 20
  | 12 => productAndStoreSources scheme 14 20 22++productAndStoreSources scheme 20 16 24++
      productAndStoreSources scheme 22 16 26
  | 13 => zeroOutputSources++outputAccumulateSources 12 0 0 1++outputAccumulateSources 26 0 0 1++
      outputAccumulateSources 22 0 1 (-1)++outputAccumulateSources 24 1 0 (-1)++outputAccumulateSources 20 1 1 1
  | 14 => [program [.add 16 1200 1110,.add 17 1200 1112],NLAComplexScalarInverse.scalarInverseProgram]
  | _ => []

def nextBlock : ℕ → ℕ
  | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0 | 6 => 7 | 8 => 9 | 9 => 10
  | 10 => 4 | 11 => 12 | 12 => 13 | 13 => 5 | 14 => 5 | _ => 15

def blockSize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  if b = 0 then 5 else if b = 5 ∨ b = 7 ∨ b = 15 then 1 else programSize (sources scheme b)

def address {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : ℕ :=
  (((List.range 16).map (blockSize scheme)).take b).sum

def block {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  if b = 0 then [
    .indexLiteral 1110 0 1,.indexLiteral 1111 1 2,.indexLiteral 1112 2 3,
    .indexLiteral 1114 (arenaCoefficient q R) 4,
    .indexBranchLT 1100 1112 (address scheme 14) (address scheme 1)]
  else if b = 5 then [.indexBranchLT 1202 1111 (address scheme 15) (address scheme 6)]
  else if b = 7 then [.indexBranchLT 1101 1111 (address scheme 8) (address scheme 11)]
  else if b = 15 then [.halt]
  else chainCode (sources scheme b) (address scheme b) (address scheme (nextBlock b))

/-- One fixed program for each fixed rational matrix scheme; runtime n never
occurs as a program-construction parameter. -/
def inverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  (List.range 16).flatMap (block scheme)

def beforeBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 16).take b).flatMap (block scheme)

def afterBlocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) : Program :=
  ((List.range 16).drop (b+1)).flatMap (block scheme)

theorem block_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) :
    (block scheme b).length = blockSize scheme b := by
  by_cases h0 : b = 0
  · simp [block,blockSize,h0]
  · by_cases h5 : b = 5
    · simp [block,blockSize,h0,h5]
    · by_cases h7 : b = 7
      · simp [block,blockSize,h0,h5,h7]
      · by_cases h15 : b = 15
        · simp [block,blockSize,h0,h5,h7,h15]
        · simp [block,blockSize,h0,h5,h7,h15,chainCode_length,programSize]

theorem program_split {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 16) :
    inverseProgram scheme = beforeBlocks scheme b++block scheme b++afterBlocks scheme b := by
  interval_cases b <;> simp [inverseProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b : ℕ) (hb : b < 16) :
    (beforeBlocks scheme b).length = address scheme b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length]

theorem return_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 5) :
    (inverseProgram scheme)[s.pc]? = some (.indexBranchLT 1202 1111 (address scheme 15) (address scheme 6)) := by
  rw [hpc,program_split scheme 5 (by decide),←beforeBlocks_length scheme 5 (by decide)]
  simpa only [block,show (5:ℕ) ≠ 0 by decide,ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 5) (afterBlocks scheme 5)
      (.indexBranchLT 1202 1111 (address scheme 15) (address scheme 6))

theorem stage_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 7) :
    (inverseProgram scheme)[s.pc]? = some (.indexBranchLT 1101 1111 (address scheme 8) (address scheme 11)) := by
  rw [hpc,program_split scheme 7 (by decide),←beforeBlocks_length scheme 7 (by decide)]
  simpa only [block,show (7:ℕ) ≠ 0 by decide,show (7:ℕ) ≠ 5 by decide,
    ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 7) (afterBlocks scheme 7)
      (.indexBranchLT 1101 1111 (address scheme 8) (address scheme 11))

theorem execute_sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (b ticks : ℕ)
    (hb : b < 16) (h0 : b ≠ 0) (h5 : b ≠ 5) (h7 : b ≠ 7) (h15 : b ≠ 15)
    (hNonempty : sources scheme b ≠ []) (initial final : MachineState)
    (hpc : initial.pc = address scheme b) (hTrace : ChainExecution (sources scheme b) initial ticks final) :
    execute (inverseProgram scheme) ticks initial = some {final with pc := address scheme (nextBlock b)} := by
  have hCompiled := chainExecution_compile hTrace (beforeBlocks scheme b) (afterBlocks scheme b)
    (address scheme (nextBlock b))
  rw [beforeBlocks_length scheme b hb] at hCompiled
  have hBlock : block scheme b = chainCode (sources scheme b) (address scheme b)
      (address scheme (nextBlock b)) := by simp [block,h0,h5,h7,h15]
  rw [←hBlock,←program_split scheme b hb] at hCompiled
  have hStart : {initial with pc := address scheme b} = initial := by rw [←hpc]
  simpa only [hStart,if_neg hNonempty] using hCompiled

def entryReady {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with
    pc := if s.indices 1100 < 2 then address scheme 14 else address scheme 1
    indices := Function.update (Function.update (Function.update (Function.update
      s.indices 1110 0) 1111 1) 1112 2) 1114 (arenaCoefficient q R)}

theorem entry_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = 0) : execute (inverseProgram scheme) 5 s = some (entryReady scheme s) := by
  rw [program_split scheme 0 (by decide)]
  have hBefore : beforeBlocks scheme 0 = [] := rfl
  rw [hBefore,List.nil_append]
  simp [execute,step,block,hpc,entryReady]

theorem leaf_source_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (base : ℕ)
    (s : MachineState) (hBase : s.indices 1200 = base)
    (hZero : s.indices 1110 = 0) (hTwo : s.indices 1112 = 2)
    (hz : NLAComplexScalarInverse.complexWord s.memory base ≠ 0) :
    ∃ final, ChainExecution (sources scheme 14) s 18 final ∧
      NLAComplexScalarInverse.complexWord final.memory (base+2) =
        (NLAComplexScalarInverse.complexWord s.memory base)⁻¹ ∧
      (∀ a, a ≠ base+2 → a ≠ base+3 → final.memory a = s.memory a) ∧
      (∀ i, i ∉ [1,3,16,17] → final.indices i = s.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = s.registers i) := by
  let assignments : List Assignment := [.add 16 1200 1110,.add 17 1200 1112]
  let arguments := run assignments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct assignments {s with pc := 0} rfl
  have h16 : arguments.indices 16 = base := by
    simp [arguments,assignments,run,applyAssignment,value,destination,hBase,hZero]
  have h17 : arguments.indices 17 = base+2 := by
    simp [arguments,assignments,run,applyAssignment,value,destination,hBase,hTwo]
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hRegisters : arguments.registers = s.registers := run_reals _ _
  obtain ⟨final,he,hh,hp,hw,hm,hi,hr⟩ := NLAComplexScalarInverse.scalarInverseProgram_correct
    {arguments with pc := 0} rfl (by simpa only [h16,hMemory] using hz)
  have hTail := ChainExecution.cons NLAComplexScalarInverse.scalarInverseProgram [] arguments final final
    14 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program assignments) _ s arguments final 2 _ heArgs hhArgs hTail
  refine ⟨final,hTrace,?_,?_,?_,?_⟩
  · simpa only [h16,h17,hMemory] using hw
  · intro a h2 h3
    exact (hm a (by simpa only [h17] using h2) (by simpa only [h17,Nat.add_assoc] using h3)).trans (congrFun hMemory a)
  · intro i hOut
    rw [hi i (by simp_all) (by simp_all)]
    exact run_index_outside assignments {s with pc := 0} i (by simp_all [assignments,destination])
  · intro i hI
    exact (hr i hI).trans (congrFun hRegisters i)

theorem leaf_execution {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (base : ℕ)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 1100 = 1) (hBase : s.indices 1200 = base)
    (hz : NLAComplexScalarInverse.complexWord s.memory base ≠ 0) :
    ∃ final, execute (inverseProgram scheme) 23 s = some final ∧ final.pc = address scheme 5 ∧
      NLAComplexScalarInverse.complexWord final.memory (base+2) =
        (NLAComplexScalarInverse.complexWord s.memory base)⁻¹ ∧
      (∀ a, a ≠ base+2 → a ≠ base+3 → final.memory a = s.memory a) ∧
      final.indices 1100 = 1 ∧ final.indices 1200 = base ∧
      final.indices 1201 = s.indices 1201 ∧ final.indices 1202 = s.indices 1202 ∧
      final.indices 1110 = 0 ∧ final.indices 1111 = 1 ∧ final.indices 1112 = 2 ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := entryReady scheme s
  have hEntry := entry_execute scheme s hpc
  have hpReady : ready.pc = address scheme 14 := by simp [ready,entryReady,hN]
  have hReadyBase : ready.indices 1200 = base := by simpa [ready,entryReady] using hBase
  obtain ⟨result,hTrace,hw,hm,hi,hr⟩ := leaf_source_trace scheme base ready hReadyBase
    (by simp [ready,entryReady]) (by simp [ready,entryReady]) hz
  have hLeaf := execute_sources scheme 14 18 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources]) ready result hpReady hTrace
  let final : MachineState := {result with pc := address scheme 5}
  have he : execute (inverseProgram scheme) 23 s = some final := by
    rw [show 23 = 5+18 by decide,execute_add,hEntry,Option.bind_some]
    exact hLeaf
  refine ⟨final,he,rfl,hw,hm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi 1100 (by decide)).trans (by simp [ready,entryReady,hN])
  · exact (hi 1200 (by decide)).trans hReadyBase
  · exact (hi 1201 (by decide)).trans (by simp [ready,entryReady])
  · exact (hi 1202 (by decide)).trans (by simp [ready,entryReady])
  · exact (hi 1110 (by decide)).trans (by simp [ready,entryReady])
  · exact (hi 1111 (by decide)).trans (by simp [ready,entryReady])
  · exact (hi 1112 (by decide)).trans (by simp [ready,entryReady])
  · intro i hI
    exact (hi i (by simp;omega)).trans (by
      simp [ready,entryReady,show i ≠ 1110 by omega,show i ≠ 1111 by omega,
        show i ≠ 1112 by omega,show i ≠ 1114 by omega])
  · intro i hI
    exact hr i (by omega)

end NLAUniformPositiveInverseProgram
