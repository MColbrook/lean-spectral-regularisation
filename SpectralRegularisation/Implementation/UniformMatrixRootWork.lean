module

public import SpectralRegularisation.Implementation.MatrixRuntimeBoundWork
public import SpectralRegularisation.Implementation.MatrixRadixPaddingWork
public import SpectralRegularisation.Implementation.MatrixRootSetupWork
public import SpectralRegularisation.Implementation.MatrixPaddingMemoryWork

@[expose] public section

noncomputable section
namespace NLAUniformMatrixRoot

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAUniformMatrixSchedulerTerms
open NLAUniformMatrixRecursiveExecution NLAMatrixMemoryRefinement NLAMatrixRootSetup
open NLAMatrixRadixPadding NLAMatrixPaddingMemory

/-! Fixed arbitrary-size root program. The code definition includes every
preparation, table writer, padding copy, shared recursive core and final crop;
full execution/cost assembly is under development. -/

def tablePointerProgram : Program := [.indexAdd 5 1023 1011 1,.halt]
def zeroPadSetup : Program := [
  .indexMul 0 64 64 1,.indexAdd 0 0 0 2,.indexAdd 0 0 0 3,.indexAdd 16 1001 1011 4,.halt]
def copyASetup : Program := [
  .indexAdd 0 1004 1011 1,.indexAdd 20 64 1011 2,
  .indexAdd 16 1005 1011 3,.indexAdd 17 1001 1011 4,.literal 8 1 5,.halt]
def copyBSetup : Program := [
  .indexMul 67 64 64 1,.indexAdd 67 67 67 2,.indexAdd 17 1001 67 3,
  .indexAdd 0 1004 1011 4,.indexAdd 20 64 1011 5,.indexAdd 16 1006 1011 6,.literal 8 1 7,.halt]
def rootStackSetup : Program := [.indexAdd 1002 1000 1011 1,.halt]
def cropSetup : Program := [
  .indexAdd 0 1004 1011 1,.indexAdd 20 64 1011 2,
  .indexMul 67 64 64 3,.indexAdd 67 67 67 4,.indexAdd 67 67 67 5,
  .indexAdd 16 1001 67 6,.indexAdd 17 1007 1011 7,.halt]

def rootSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [paddingProgram q] ++ setupSources q R ++ [
    tablePointerProgram,coefficientProgram scheme,zeroPadSetup,NLAMemoryZero.zeroProgram,
    copyASetup,NLARealWeightedBlockAxpy.blockAxpyProgram,copyBSetup,NLARealWeightedBlockAxpy.blockAxpyProgram,
    rootStackSetup,coreProgram q R,cropSetup,NLAMatrixBlockGather.blockGatherProgram]

/-- Fixed finite code depending only on one fixed rational scheme, not n. -/
def rootProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (rootSources scheme) 0 (programSize (rootSources scheme)) ++ [.halt]

theorem rootProgram_length {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rootProgram scheme).length = (9*R+263)*q*q+348 := by
  simp only [rootProgram,List.length_append,List.length_singleton,chainCode_length]
  change programSize (rootSources scheme)+1 = _
  simp only [rootSources,programSize_append]
  rw [setupSources_size]
  simp only [programSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    paddingProgram_length,coefficientProgram_length,NLAMemoryZero.zeroProgram_length,
    NLARealWeightedBlockAxpy.blockAxpyProgram_length,coreProgram_length,NLAMatrixBlockGather.blockGatherProgram_length,
    tablePointerProgram,zeroPadSetup,copyASetup,copyBSetup,rootStackSetup,cropSetup,
    List.length_cons,List.length_nil]
  ring

def tablePointerReady (s : MachineState) : MachineState :=
  {s with pc := 1,indices := Function.update s.indices 5 (s.indices 1023)}

def zeroPadReady (s : MachineState) : MachineState :=
  {s with pc := 4,indices := Function.update (Function.update s.indices 0 (4*s.indices 64*s.indices 64)) 16 (s.indices 1001)}

def copyAReady (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      0 (s.indices 1004)) 20 (s.indices 64)) 16 (s.indices 1005)) 17 (s.indices 1001)
    registers := Function.update s.registers 8 1}

def copyBReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 67 (s.indices 64*s.indices 64)
  let ix := Function.update ix 67 (2*s.indices 64*s.indices 64)
  let ix := Function.update ix 17 (s.indices 1001+2*s.indices 64*s.indices 64)
  let ix := Function.update ix 0 (s.indices 1004)
  let ix := Function.update ix 20 (s.indices 64)
  let ix := Function.update ix 16 (s.indices 1006)
  {s with pc := 7,indices := ix,registers := Function.update s.registers 8 1}

def rootStackReady (s : MachineState) : MachineState :=
  {s with pc := 1,indices := Function.update s.indices 1002 (s.indices 1000)}

def cropReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 0 (s.indices 1004)
  let ix := Function.update ix 20 (s.indices 64)
  let ix := Function.update ix 67 (s.indices 64*s.indices 64)
  let ix := Function.update ix 67 (2*s.indices 64*s.indices 64)
  let ix := Function.update ix 67 (4*s.indices 64*s.indices 64)
  let ix := Function.update ix 16 (s.indices 1001+4*s.indices 64*s.indices 64)
  {s with pc := 7,indices := Function.update ix 17 (s.indices 1007)}

theorem tablePointer_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute tablePointerProgram 1 s = some (tablePointerReady s) := by
  simp [execute,step,tablePointerProgram,tablePointerReady,hpc,hZero]

theorem zeroPadSetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute zeroPadSetup 4 s = some (zeroPadReady s) := by
  have hTwo : s.indices 64*s.indices 64+s.indices 64*s.indices 64 = 2*s.indices 64*s.indices 64 := by ring
  have hFour : 2*s.indices 64*s.indices 64+2*s.indices 64*s.indices 64 = 4*s.indices 64*s.indices 64 := by ring
  simp [execute,step,zeroPadSetup,zeroPadReady,hpc,hZero,hTwo,hFour]

theorem copyASetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute copyASetup 5 s = some (copyAReady s) := by
  simp [execute,step,copyASetup,copyAReady,hpc,hZero]

theorem copyBSetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute copyBSetup 7 s = some (copyBReady s) := by
  have hTwo : s.indices 64*s.indices 64+s.indices 64*s.indices 64 = 2*s.indices 64*s.indices 64 := by ring
  simp [execute,step,copyBSetup,copyBReady,hpc,hZero,hTwo]

theorem rootStackSetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute rootStackSetup 1 s = some (rootStackReady s) := by
  simp [execute,step,rootStackSetup,rootStackReady,hpc,hZero]

theorem cropSetup_execute (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1011 = 0) :
    execute cropSetup 7 s = some (cropReady s) := by
  have hTwo : s.indices 64*s.indices 64+s.indices 64*s.indices 64 = 2*s.indices 64*s.indices 64 := by ring
  have hFour : 2*s.indices 64*s.indices 64+2*s.indices 64*s.indices 64 = 4*s.indices 64*s.indices 64 := by ring
  simp [execute,step,cropSetup,cropReady,hpc,hZero,hTwo,hFour]


theorem nodeInputs_transfer {R N arena table cursor : ℕ} {s final : MachineState}
    (h : NodeInputs R N arena table cursor s)
    (hDimension : final.indices 64 = s.indices 64)
    (hHigh : ∀ i, 74 ≤ i → final.indices i = s.indices i) :
    NodeInputs R N arena table cursor final := by
  refine ⟨hDimension.trans h.dimension,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hHigh 1001 (by decide)).trans h.activeBase
  · exact (hHigh 1000 (by decide)).trans h.stackCursor
  · exact (hHigh 1008 (by decide)).trans h.rankLimit
  · exact (hHigh 1009 (by decide)).trans h.one
  · exact (hHigh 1011 (by decide)).trans h.zero
  · exact (hHigh 1012 (by decide)).trans h.two
  · exact (hHigh 1013 (by decide)).trans h.four
  · exact (hHigh 1023 (by decide)).trans h.coefficientBase
  · rw [hHigh 1002 (by decide)]
    exact h.rootCursor

def initializationSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [paddingProgram q] ++ setupSources q R ++ [tablePointerProgram,coefficientProgram scheme]

/-- All root dimensions, addresses, fixed controls and rational table entries
are actually constructed from ordinary inputs; the initial memory is arbitrary. -/
theorem initialization_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a b output : ℕ) (s : MachineState)
    (hN : s.indices 1004 = n) (hA : s.indices 1005 = a) (hB : s.indices 1006 = b)
    (hOutput : s.indices 1007 = output) :
    let N := q^(Nat.clog q n)
    let table := rawEnd n a b output
    let arena := table+3*(R*q*q)
    let cursor := arena+16*N*N
    ∃ ticks final, ChainExecution (initializationSources scheme) s ticks final ∧
      ticks ≤ 3*Nat.clog q n+9*(R*q*q)+37 ∧
      NodeInputs R N arena table cursor final ∧ CoefficientTable scheme final.memory table ∧
      (∀ x, x < table ∨ arena ≤ x → final.memory x = s.memory x) ∧
      final.indices 1004 = n ∧ final.indices 1005 = a ∧ final.indices 1006 = b ∧ final.indices 1007 = output ∧
      final.indices 1051 = Nat.clog q n ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  dsimp only
  let N := q^(Nat.clog q n)
  let table := rawEnd n a b output
  let arena := table+3*(R*q*q)
  let cursor := arena+16*N*N
  let padded := NLAMatrixRadixPadding.finalState {s with pc := 0} q n
  obtain ⟨hPadding,hPaddingHalt,hPadded,hDepth,hNLe,hCap,hPadMemory,hPadRegisters,hPadIndices⟩ :=
    paddingProgram_correct q n hq {s with pc := 0} rfl hN
  change execute (paddingProgram q) (3*Nat.clog q n+5) {s with pc := 0} = some padded at hPadding
  change Halted (paddingProgram q) padded at hPaddingHalt
  have hPaddedN : padded.indices 64 = N := hPadded
  have hPN : padded.indices 1004 = n := (hPadIndices _ (by decide)).trans hN
  have hPA : padded.indices 1005 = a := (hPadIndices _ (by decide)).trans hA
  have hPB : padded.indices 1006 = b := (hPadIndices _ (by decide)).trans hB
  have hPO : padded.indices 1007 = output := (hPadIndices _ (by decide)).trans hOutput
  obtain ⟨setupTicks,setup,hSetup,hSetupTicks,hReady,hSetupMemory,hSetupRegisters,hSN,hSA,hSB,hSO,
      hSetupDepth,hSetupIndices⟩ := setupSources_trace q R n N a b output padded hPN hPA hPB hPO hPaddedN
  let pointed := tablePointerReady {setup with pc := 0}
  have hPointer := tablePointer_execute {setup with pc := 0} rfl hReady.zero
  change execute tablePointerProgram 1 {setup with pc := 0} = some pointed at hPointer
  have hPointerHalt : Halted tablePointerProgram pointed := by simp [Halted,pointed,tablePointerReady,tablePointerProgram]
  have hPointBase : pointed.indices 5 = table := by simp [pointed,tablePointerReady,hReady.coefficientBase,table]
  obtain ⟨final,hWriter,hWriterHalt,hWriterPC,hWriterEnd,hTable,hWriterMemory,hWriterIndices,hWriterRegisters⟩ :=
    coefficientProgram_correct scheme table {pointed with pc := 0} rfl hPointBase
  have hPointIndices (i : ℕ) (hi : 7 ≤ i) : pointed.indices i = setup.indices i := by
    simp [pointed,tablePointerReady,Function.update_of_ne (by omega : i ≠ 5)]
  have hFinalIndices (i : ℕ) (hi : 7 ≤ i) : final.indices i = setup.indices i :=
    (hWriterIndices i (by omega) (by omega)).trans (hPointIndices i hi)
  have hFinalReady := nodeInputs_transfer hReady (hFinalIndices 64 (by decide))
    (fun i hi => hFinalIndices i (by omega))
  have hTailWriter := ChainExecution.cons _ [] pointed final final (9*(R*q*q)+1) 0 hWriter hWriterHalt (ChainExecution.nil final)
  have hTailPointer := ChainExecution.cons _ _ setup pointed final 1 _ hPointer hPointerHalt hTailWriter
  have hSetupAndWriter := NLAMatrixLinearForms.chainExecution_append hSetup hTailPointer
  have hTrace := ChainExecution.cons _ _ s padded final (3*Nat.clog q n+5) _ hPadding hPaddingHalt hSetupAndWriter
  have hClock : (3*Nat.clog q n+5)+1+(setupTicks+(1+1+((9*(R*q*q)+1)+1+0))) =
      3*Nat.clog q n+setupTicks+9*(R*q*q)+10 := by omega
  refine ⟨3*Nat.clog q n+setupTicks+9*(R*q*q)+10,final,?_,by omega,hFinalReady,hTable,?_,
    (hFinalIndices 1004 (by decide)).trans hSN,(hFinalIndices 1005 (by decide)).trans hSA,
    (hFinalIndices 1006 (by decide)).trans hSB,(hFinalIndices 1007 (by decide)).trans hSO,?_,?_,?_⟩
  · simpa only [initializationSources,List.append_assoc,List.cons_append,List.nil_append,hClock] using hTrace
  · intro x hx
    have hMem := hWriterMemory x hx
    exact hMem.trans (congrFun hSetupMemory x)
  · exact (hFinalIndices 1051 (by decide)).trans (hSetupDepth.trans hDepth)
  · intro i hi
    exact (hFinalIndices i (by omega)).trans
      ((hSetupIndices i hi).trans (hPadIndices i (by simp; omega)))
  · intro i hi
    exact (hWriterRegisters i (by omega)).trans ((congrFun hSetupRegisters i))


theorem zeroPadReady_inputs {R N arena table cursor : ℕ} {s : MachineState}
    (h : NodeInputs R N arena table cursor s) :
    NodeInputs R N arena table cursor (zeroPadReady s) := by
  apply nodeInputs_transfer h
  · simp [zeroPadReady]
  · intro i hi
    simp [zeroPadReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 16)]

theorem copyAReady_inputs {R N arena table cursor : ℕ} {s : MachineState}
    (h : NodeInputs R N arena table cursor s) :
    NodeInputs R N arena table cursor (copyAReady s) := by
  apply nodeInputs_transfer h
  · simp [copyAReady]
  · intro i hi
    simp [copyAReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 20),
      Function.update_of_ne (by omega : i ≠ 16),Function.update_of_ne (by omega : i ≠ 17)]

theorem copyBReady_inputs {R N arena table cursor : ℕ} {s : MachineState}
    (h : NodeInputs R N arena table cursor s) :
    NodeInputs R N arena table cursor (copyBReady s) := by
  apply nodeInputs_transfer h
  · simp [copyBReady]
  · intro i hi
    simp [copyBReady,Function.update_of_ne (by omega : i ≠ 67),Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 17)]

theorem rootStackReady_inputs {R N arena table cursor : ℕ} {s : MachineState}
    (h : NodeInputs R N arena table cursor s) :
    NodeInputs R N arena table cursor (rootStackReady s) := by
  constructor <;> simp [rootStackReady,h.dimension,h.activeBase,h.stackCursor,h.rankLimit,h.one,h.zero,
    h.two,h.four,h.coefficientBase]

def paddingSources : List Program := [zeroPadSetup,NLAMemoryZero.zeroProgram,
  copyASetup,NLARealWeightedBlockAxpy.blockAxpyProgram,copyBSetup,NLARealWeightedBlockAxpy.blockAxpyProgram,rootStackSetup]


def clearAndASources : List Program :=
  [zeroPadSetup,NLAMemoryZero.zeroProgram,copyASetup,NLARealWeightedBlockAxpy.blockAxpyProgram]

/-- The initial four sources really clear both padded arrays and copy raw A;
the second padded array remains zero, with the complete input memory arbitrary. -/
theorem clear_and_A_trace (R n N arena table cursor a : ℕ) (hN : n ≤ N)
    (s : MachineState) (hReady : NodeInputs R N arena table cursor s)
    (hRawN : s.indices 1004 = n) (hRawA : s.indices 1005 = a) (hSourceBefore : a+2*n*n ≤ arena) :
    ∃ ticks final, ChainExecution clearAndASources s ticks final ∧
      ticks ≤ 16*N*N+18*n*n+5*n+28 ∧
      NodeInputs R N arena table cursor final ∧
      readMatrix final.memory arena N = NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix s.memory a n) ∧
      readMatrix final.memory (arena+2*N*N) N = 0 ∧
      (∀ x, x < arena ∨ arena+4*N*N ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let prepared := zeroPadReady {s with pc := 0}
  have hPrepare := zeroPadSetup_execute {s with pc := 0} rfl hReady.zero
  change execute zeroPadSetup 4 {s with pc := 0} = some prepared at hPrepare
  have hPrepareHalt : Halted zeroPadSetup prepared := by simp [Halted,prepared,zeroPadReady,zeroPadSetup]
  have hPreparedReady := zeroPadReady_inputs (hReady.with_pc 0)
  have hPreparedHigh (i : ℕ) (hi : 74 ≤ i) : prepared.indices i = s.indices i := by
    simp [prepared,zeroPadReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 16)]
  obtain ⟨zeroTicks,zeroed,hZero,hZeroHalt,hZeroPC,hZeroTicks,hZeroWords,hZeroMemory,hZeroCount,hZeroEnd,
      hZeroIndices,hZeroRegisters⟩ :=
    NLAMemoryZero.zeroProgram_correct (4*N*N) arena {prepared with pc := 0} rfl
      (by simp [prepared,zeroPadReady,hReady.dimension]) (by simp [prepared,zeroPadReady,hReady.activeBase])
  have hZeroReady := nodeInputs_transfer hPreparedReady (hZeroIndices 64 (by decide))
    (fun i hi => hZeroIndices i (by omega))
  have hZeroHigh (i : ℕ) (hi : 74 ≤ i) : zeroed.indices i = s.indices i :=
    (hZeroIndices i (by omega)).trans (hPreparedHigh i hi)
  have hCleared := cleared_pair_matrices arena N zeroed.memory hZeroWords
  have hZeroLow : ∀ x, x < arena → zeroed.memory x = s.memory x :=
    fun x hx => hZeroMemory x (Or.inl hx)
  have hSourceMatrix : readMatrix zeroed.memory a n = readMatrix s.memory a n :=
    readMatrix_low_frame s.memory zeroed.memory a n arena hSourceBefore hZeroLow
  let arguments := copyAReady {zeroed with pc := 0}
  have hArguments := copyASetup_execute {zeroed with pc := 0} rfl hZeroReady.zero
  change execute copyASetup 5 {zeroed with pc := 0} = some arguments at hArguments
  have hArgumentsHalt : Halted copyASetup arguments := by simp [Halted,arguments,copyAReady,copyASetup]
  have hArgumentsReady := copyAReady_inputs (hZeroReady.with_pc 0)
  have hArgumentsHigh (i : ℕ) (hi : 74 ≤ i) : arguments.indices i = zeroed.indices i := by
    simp [arguments,copyAReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 20),
      Function.update_of_ne (by omega : i ≠ 16),Function.update_of_ne (by omega : i ≠ 17)]
  obtain ⟨copyTicks,final,hCopy,hCopyHalt,hCopyPC,hCopyTicks,hPadded,hCopyMemory,hSourceMemory,hCopyIndices,hCopyRegisters⟩ :=
    copy_zeroPad_execute n N a arena hN {arguments with pc := 0} rfl
      (by simp [arguments,copyAReady,(hZeroHigh 1004 (by decide)).trans hRawN])
      (by simp [arguments,copyAReady,hZeroReady.dimension])
      (by simp [arguments,copyAReady,(hZeroHigh 1005 (by decide)).trans hRawA])
      (by simp [arguments,copyAReady,hZeroReady.activeBase])
      (by simp [arguments,copyAReady]) hSourceBefore hCleared.1
  have hCoarseFrame := strided_frame_outside n N arena hN arguments.memory final.memory hCopyMemory
  have hSmall := Nat.mul_le_mul_left (2*N) hN
  have hBFrame : readMatrix final.memory (arena+2*N*N) N = readMatrix zeroed.memory (arena+2*N*N) N :=
    readMatrix_after_frame final.memory zeroed.memory (arena+2*N*N) N arena (2*N*n)
      hCoarseFrame (by omega)
  have hFinalReady := nodeInputs_transfer hArgumentsReady (hCopyIndices 64 (by decide))
    (fun i hi => hCopyIndices i (by omega))
  have hTail4 := ChainExecution.cons _ [] arguments final final copyTicks 0 hCopy hCopyHalt (ChainExecution.nil final)
  have hTail3 := ChainExecution.cons _ _ zeroed arguments final 5 _ hArguments hArgumentsHalt hTail4
  have hTail2 := ChainExecution.cons _ _ prepared zeroed final zeroTicks _ hZero hZeroHalt hTail3
  have hTrace := ChainExecution.cons _ _ s prepared final 4 _ hPrepare hPrepareHalt hTail2
  have hClock : 5+(zeroTicks+1+(6+(copyTicks+1+0))) = zeroTicks+copyTicks+13 := by omega
  change readMatrix final.memory arena N =
    NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix zeroed.memory a n) at hPadded
  refine ⟨zeroTicks+copyTicks+13,final,?_,by nlinarith only [hZeroTicks,hCopyTicks],hFinalReady,?_,
    hBFrame.trans hCleared.2,?_,?_,?_⟩
  · simpa only [clearAndASources,hClock] using hTrace
  · simpa only [hSourceMatrix] using hPadded
  · intro x hx
    have hCopyOutside : x < arena ∨ arena+2*N*n ≤ x := by
      rcases hx with hx | hx
      · exact Or.inl hx
      · right; nlinarith only [hSmall,hx,Nat.zero_le (N*N)]
    exact (hCoarseFrame x hCopyOutside).trans (hZeroMemory x hx)
  · intro i hi
    exact (hCopyIndices i (by omega)).trans ((hArgumentsHigh i hi).trans (hZeroHigh i hi))
  · intro i hi
    have hArgumentsRegisters : arguments.registers i = zeroed.registers i := by
      simp [arguments,copyAReady,Function.update_of_ne (by omega : i ≠ 8)]
    exact (hCopyRegisters i (by omega)).trans (hArgumentsRegisters.trans (hZeroRegisters i (by omega)))


def copyBAndRootSources : List Program :=
  [copyBSetup,NLARealWeightedBlockAxpy.blockAxpyProgram,rootStackSetup]

theorem copy_B_and_root_trace (R n N arena table cursor b : ℕ) (hN : n ≤ N)
    (s : MachineState) (hReady : NodeInputs R N arena table cursor s)
    (hRawN : s.indices 1004 = n) (hRawB : s.indices 1006 = b) (hSourceBefore : b+2*n*n ≤ arena)
    (hZeroB : readMatrix s.memory (arena+2*N*N) N = 0) :
    ∃ ticks final, ChainExecution copyBAndRootSources s ticks final ∧ ticks ≤ 18*n*n+5*n+21 ∧
      NodeInputs R N arena table cursor final ∧ final.indices 1002 = cursor ∧
      readMatrix final.memory arena N = readMatrix s.memory arena N ∧
      readMatrix final.memory (arena+2*N*N) N =
        NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix s.memory b n) ∧
      (∀ x, x < arena ∨ arena+4*N*N ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 74 ≤ i → i ≠ 1002 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let arguments := copyBReady {s with pc := 0}
  have hArguments := copyBSetup_execute {s with pc := 0} rfl hReady.zero
  change execute copyBSetup 7 {s with pc := 0} = some arguments at hArguments
  have hArgumentsHalt : Halted copyBSetup arguments := by simp [Halted,arguments,copyBReady,copyBSetup]
  have hArgumentsReady := copyBReady_inputs (hReady.with_pc 0)
  have hArgumentsHigh (i : ℕ) (hi : 74 ≤ i) : arguments.indices i = s.indices i := by
    simp [arguments,copyBReady,Function.update_of_ne (by omega : i ≠ 67),Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 17)]
  obtain ⟨copyTicks,copied,hCopy,hCopyHalt,hCopyPC,hCopyTicks,hPadded,hCopyMemory,hSourceMemory,hCopyIndices,hCopyRegisters⟩ :=
    copy_zeroPad_execute n N b (arena+2*N*N) hN {arguments with pc := 0} rfl
      (by simp [arguments,copyBReady,hRawN]) (by simp [arguments,copyBReady,hReady.dimension])
      (by simp [arguments,copyBReady,hRawB]) (by simp [arguments,copyBReady,hReady.activeBase,hReady.dimension])
      (by simp [arguments,copyBReady]) (by omega) hZeroB
  have hCoarseFrame := strided_frame_outside n N (arena+2*N*N) hN arguments.memory copied.memory hCopyMemory
  have hAFrame : readMatrix copied.memory arena N = readMatrix s.memory arena N :=
    readMatrix_low_frame s.memory copied.memory arena N (arena+2*N*N) le_rfl
      (fun x hx => hCoarseFrame x (Or.inl hx))
  have hCopiedReady := nodeInputs_transfer hArgumentsReady (hCopyIndices 64 (by decide))
    (fun i hi => hCopyIndices i (by omega))
  let final := rootStackReady {copied with pc := 0}
  have hReset := rootStackSetup_execute {copied with pc := 0} rfl hCopiedReady.zero
  change execute rootStackSetup 1 {copied with pc := 0} = some final at hReset
  have hResetHalt : Halted rootStackSetup final := by simp [Halted,final,rootStackReady,rootStackSetup]
  have hFinalReady := rootStackReady_inputs (hCopiedReady.with_pc 0)
  have hTail3 := ChainExecution.cons _ [] copied final final 1 0 hReset hResetHalt (ChainExecution.nil final)
  have hTail2 := ChainExecution.cons _ _ arguments copied final copyTicks _ hCopy hCopyHalt hTail3
  have hTrace := ChainExecution.cons _ _ s arguments final 7 _ hArguments hArgumentsHalt hTail2
  have hClock : 8+(copyTicks+1+(1+1+0)) = copyTicks+11 := by omega
  refine ⟨copyTicks+11,final,?_,by omega,hFinalReady,?_,hAFrame,hPadded,?_,?_,?_⟩
  · simpa only [copyBAndRootSources,hClock] using hTrace
  · simp [final,rootStackReady,hCopiedReady.stackCursor]
  · intro x hx
    apply hCoarseFrame x
    rcases hx with hx | hx
    · left; omega
    · right
      have hSmall := Nat.mul_le_mul_left (2*N) hN
      nlinarith only [hSmall,hx]
  · intro i hi h1002
    have hResetFrame : final.indices i = copied.indices i := by
      simp [final,rootStackReady,Function.update_of_ne h1002]
    exact hResetFrame.trans ((hCopyIndices i (by omega)).trans (hArgumentsHigh i hi))
  · intro i hi
    have hArgumentRegisters : arguments.registers i = s.registers i := by
      simp [arguments,copyBReady,Function.update_of_ne (by omega : i ≠ 8)]
    exact (hCopyRegisters i (by omega)).trans hArgumentRegisters

/-- Both actual padded input matrices and the root stack-base equality are
derived by this seven-source trace, including actual clearing and both copies. -/
theorem inputPadding_trace (R n N arena table cursor a b : ℕ) (hN : n ≤ N)
    (s : MachineState) (hReady : NodeInputs R N arena table cursor s)
    (hRawN : s.indices 1004 = n) (hRawA : s.indices 1005 = a) (hRawB : s.indices 1006 = b)
    (hABefore : a+2*n*n ≤ arena) (hBBefore : b+2*n*n ≤ arena) :
    ∃ ticks final, ChainExecution paddingSources s ticks final ∧
      ticks ≤ 16*N*N+36*n*n+10*n+49 ∧ NodeInputs R N arena table cursor final ∧
      final.indices 1002 = cursor ∧
      readMatrix final.memory arena N = NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix s.memory a n) ∧
      readMatrix final.memory (arena+2*N*N) N =
        NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix s.memory b n) ∧
      (∀ x, x < arena ∨ arena+4*N*N ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 74 ≤ i → i ≠ 1002 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨aTicks,aState,hATrace,hATicks,hAReady,hA,hZeroB,hAMemory,hAIndices,hARegisters⟩ :=
    clear_and_A_trace R n N arena table cursor a hN s hReady hRawN hRawA hABefore
  obtain ⟨bTicks,final,hBTrace,hBTicks,hReadyFinal,hRoot,hAFrame,hB,hBMemory,hBIndices,hBRegisters⟩ :=
    copy_B_and_root_trace R n N arena table cursor b hN aState hAReady
      ((hAIndices 1004 (by decide)).trans hRawN) ((hAIndices 1006 (by decide)).trans hRawB) hBBefore hZeroB
  have hSourceB : readMatrix aState.memory b n = readMatrix s.memory b n :=
    readMatrix_low_frame s.memory aState.memory b n arena hBBefore (fun x hx => hAMemory x (Or.inl hx))
  refine ⟨aTicks+bTicks,final,?_,by nlinarith only [hATicks,hBTicks],hReadyFinal,hRoot,hAFrame.trans hA,?_,?_,?_,?_⟩
  · simpa only [paddingSources,clearAndASources,copyBAndRootSources,List.cons_append,List.nil_append] using
      NLAMatrixLinearForms.chainExecution_append hATrace hBTrace
  · simpa only [hSourceB] using hB
  · intro x hx
    exact (hBMemory x hx).trans (hAMemory x hx)
  · intro i hi h1002
    exact (hBIndices i hi h1002).trans (hAIndices i hi)
  · intro i hi
    exact (hBRegisters i hi).trans (hARegisters i hi)


theorem readBlock_crop (n N base : ℕ) (hN : n ≤ N) (memory : ℕ → ℝ) :
    readBlock memory base N n 0 0 =
      NLAFixedRankMatrixRecursion.crop n N hN (readMatrix memory base N) := by
  ext i j
  simp [readBlock,readMatrix,NLAFixedRankMatrixRecursion.crop,Matrix.submatrix,
    NLAMatrixBlockGather.complexWord,paddingEquiv_inl_value]

theorem core_halt_fetch (q R : ℕ) :
    (coreProgram q R)[coreLabel q R 8]? = some .halt := by
  have h := assembled_branch_fetch (coreParts q R) 8 (by simp [coreParts_length])
    (fun _ => .halt) (by rfl)
  exact h

def coreCropSources (q R : ℕ) : List Program :=
  [coreProgram q R,cropSetup,NLAMatrixBlockGather.blockGatherProgram]

/-- The shared node executes its actual root-return guard, then actual address
setup and gather crop. Its value specification reads its actual input arrays. -/
theorem core_crop_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n depth arena table cursor output : ℕ) (hN : n ≤ q^depth)
    (s : MachineState) (hReady : NodeInputs R (q^depth) arena table cursor s)
    (hRawN : s.indices 1004 = n) (hOutput : s.indices 1007 = output)
    (hRoot : s.indices 1002 = cursor) (hTableBefore : table+3*(R*q*q) ≤ arena)
    (hTable : CoefficientTable scheme s.memory table) (hArena : arenaEnd arena (q^depth) ≤ cursor)
    (hOutputBefore : output+2*n*n ≤ arena) :
    ∃ ticks final, ChainExecution (coreCropSources q R) s ticks final ∧
      ticks ≤ nodeClock q R depth+27*n*n+38 ∧
      readMatrix final.memory output n =
        NLAFixedRankMatrixRecursion.crop n (q^depth) hN
          (readMatrix s.memory arena (q^depth)*readMatrix s.memory (arena+2*(q^depth)*(q^depth)) (q^depth)) ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < arena ∨ cursor+3*depth ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let N := q^depth
  obtain ⟨node⟩ := node_correct scheme hq depth arena table cursor {s with pc := 0} rfl
    (hReady.with_pc 0) hTableBefore hTable hArena
  have hNodeRoot : node.final.indices 1002 = cursor := (node.highIndices 1002 (by decide)).trans hRoot
  have hNodeCursor : node.final.indices 1000 = cursor := (node.highIndices 1000 (by decide)).trans hReady.stackCursor
  let halted : MachineState := {node.final with pc := coreLabel q R 8}
  have hGuard : execute (coreProgram q R) 1 node.final = some halted := by
    have h := core_return_guard_execute q R cursor cursor node.final node.returnPC hNodeRoot hNodeCursor
    simpa only [lt_self_iff_false,ite_false] using h
  have hCore : execute (coreProgram q R) (node.ticks+1) {s with pc := 0} = some halted :=
    execution_trans node.execution hGuard
  have hCoreHalt : Halted (coreProgram q R) halted := core_halt_fetch q R
  have hHaltedReady : NodeInputs R N arena table cursor halted := by
    apply nodeInputs_transfer hReady
    · exact node.dimension.trans hReady.dimension.symm
    · intro i hi
      exact node.highIndices i hi
  have hHaltedN : halted.indices 1004 = n := (node.highIndices 1004 (by decide)).trans hRawN
  have hHaltedOutput : halted.indices 1007 = output := (node.highIndices 1007 (by decide)).trans hOutput
  let arguments := cropReady {halted with pc := 0}
  have hArguments := cropSetup_execute {halted with pc := 0} rfl hHaltedReady.zero
  change execute cropSetup 7 {halted with pc := 0} = some arguments at hArguments
  have hArgumentsHalt : Halted cropSetup arguments := by simp [Halted,arguments,cropReady,cropSetup]
  have hArgumentsHigh (i : ℕ) (hi : 74 ≤ i) : arguments.indices i = halted.indices i := by
    have h0 : i ≠ 0 := by omega
    have h20 : i ≠ 20 := by omega
    have h67 : i ≠ 67 := by omega
    have h16 : i ≠ 16 := by omega
    have h17 : i ≠ 17 := by omega
    simp [arguments,cropReady,h0,h20,h67,h16,h17]
  obtain ⟨gatherTicks,final,hGather,hGatherHalt,hGatherTicks,hResult,hGatherMemory,hGatherIndices,hGatherRegisters⟩ :=
    gather_block_correct n N (arena+4*N*N) 0 0 output {arguments with pc := 0} hN
      (Or.inl (by nlinarith only [hOutputBefore,Nat.zero_le (N*N)])) rfl
      (by simp [arguments,cropReady,hHaltedN]) (by simp [arguments,cropReady,hHaltedReady.dimension])
      (by simp [arguments,cropReady,hHaltedReady.dimension,hHaltedReady.activeBase])
      (by simp [arguments,cropReady,hHaltedOutput])
  have hValue : readMatrix final.memory output n =
      NLAFixedRankMatrixRecursion.crop n N hN
        (readMatrix s.memory arena N*readMatrix s.memory (arena+2*N*N) N) := by
    change readMatrix final.memory output n = readBlock node.final.memory (arena+4*N*N) N n 0 0 at hResult
    rw [hResult,readBlock_crop,node.product]
  have hTail3 := ChainExecution.cons _ [] arguments final final gatherTicks 0 hGather hGatherHalt (ChainExecution.nil final)
  have hTail2 := ChainExecution.cons _ _ halted arguments final 7 _ hArguments hArgumentsHalt hTail3
  have hTrace := ChainExecution.cons _ _ s halted final (node.ticks+1) _ hCore hCoreHalt hTail2
  have hClock : (node.ticks+1)+1+(8+(gatherTicks+1+0)) = node.ticks+gatherTicks+11 := by omega
  refine ⟨node.ticks+gatherTicks+11,final,?_,?_,hValue,?_,?_,?_⟩
  · simpa only [coreCropSources,hClock] using hTrace
  · have hNodeTicks := node.clockBound
    nlinarith only [hNodeTicks,hGatherTicks]
  · intro x hOut hWork
    apply (hGatherMemory x hOut).trans
    rcases hWork with hLow | hHigh
    · exact node.lowMemory x (lt_of_lt_of_le hLow (Nat.le_add_right arena _))
    · apply node.highMemory x
      · exact hArena.trans (by omega)
      · exact Or.inr hHigh
  · intro i hi
    exact (hGatherIndices i (by omega)).trans
      ((hArgumentsHigh i (by omega)).trans (node.highIndices i (by omega)))
  · intro i hi
    exact (hGatherRegisters i (by omega)).trans (node.highRegisters i hi)


theorem rootSources_split {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    rootSources scheme = initializationSources scheme ++ paddingSources ++ coreCropSources q R := by
  simp [rootSources,initializationSources,paddingSources,coreCropSources,List.append_assoc]

theorem root_halt_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rootProgram scheme)[programSize (rootSources scheme)]? = some .halt := by
  have hLength : (chainCode (rootSources scheme) 0 (programSize (rootSources scheme))).length =
      programSize (rootSources scheme) := chainCode_length _ _ _
  unfold rootProgram
  rw [List.getElem?_append_right (by rw [hLength])]
  simp only [hLength,Nat.sub_self,List.getElem?_cons_zero]

theorem natural_le_square_succ (n : ℕ) : n ≤ n*n+1 := by nlinarith

/-- One fixed finite real-field program multiplies arbitrary n×n ordinary
interleaved complex arrays, including n0. All padding, allocation, constants,
rational coefficient words, recursion and output crop are executed and charged. -/
theorem rootProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a b output : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1004 = n) (hA : s.indices 1005 = a) (hB : s.indices 1006 = b)
    (hOutput : s.indices 1007 = output) :
    let depth := Nat.clog q n
    let N := q^depth
    let table := rawEnd n a b output
    let arena := table+3*(R*q*q)
    let cursor := arena+16*N*N
    ∃ ticks final, execute (rootProgram scheme) ticks s = some final ∧ Halted (rootProgram scheme) final ∧
      final.pc = programSize (rootSources scheme) ∧
      ticks ≤ nodeClock q R depth+100*N*N+3*depth+9*(R*q*q)+150 ∧
      readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < table ∨ cursor+3*depth ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  dsimp only
  let depth := Nat.clog q n
  let N := q^depth
  let table := rawEnd n a b output
  let arena := table+3*(R*q*q)
  let cursor := arena+16*N*N
  have hNLe : n ≤ N := Nat.le_pow_clog (by omega : 1 < q) n
  have hTableArena : table ≤ arena := Nat.le_add_right table _
  have hCover := rawEnd_covers n a b output
  have hABefore : a+2*n*n ≤ arena := hCover.1.trans hTableArena
  have hBBefore : b+2*n*n ≤ arena := hCover.2.1.trans hTableArena
  have hOBefore : output+2*n*n ≤ arena := hCover.2.2.trans hTableArena
  obtain ⟨initTicks,initialized,hInit,hInitTicks,hInitReady,hInitTable,hInitMemory,hInitN,hInitA,hInitB,hInitOutput,
      hInitDepth,hInitIndices,hInitRegisters⟩ := initialization_trace scheme hq n a b output s hN hA hB hOutput
  obtain ⟨padTicks,padded,hPadding,hPadTicks,hPadReady,hRoot,hPaddedA,hPaddedB,hPadMemory,hPadIndices,hPadRegisters⟩ :=
    inputPadding_trace R n N arena table cursor a b hNLe initialized hInitReady hInitN hInitA hInitB hABefore hBBefore
  have hInitialA : readMatrix initialized.memory a n = readMatrix s.memory a n :=
    readMatrix_low_frame s.memory initialized.memory a n table hCover.1 (fun x hx => hInitMemory x (Or.inl hx))
  have hInitialB : readMatrix initialized.memory b n = readMatrix s.memory b n :=
    readMatrix_low_frame s.memory initialized.memory b n table hCover.2.1 (fun x hx => hInitMemory x (Or.inl hx))
  rw [hInitialA] at hPaddedA
  rw [hInitialB] at hPaddedB
  have hPaddedTable : CoefficientTable scheme padded.memory table :=
    NLAMatrixLinearForms.coefficient_table_preserved_low scheme arena table 0 padded.memory initialized.memory
      (fun x hx => hPadMemory x (Or.inl (by simpa only [tempBase,Nat.mul_zero,Nat.add_zero] using hx)))
      le_rfl hInitTable
  have hPadRawN : padded.indices 1004 = n :=
    (hPadIndices 1004 (by decide) (by decide)).trans hInitN
  have hPadOutput : padded.indices 1007 = output :=
    (hPadIndices 1007 (by decide) (by decide)).trans hInitOutput
  obtain ⟨coreTicks,result,hCore,hCoreTicks,hResult,hCoreMemory,hCoreIndices,hCoreRegisters⟩ :=
    core_crop_trace scheme hq n depth arena table cursor output hNLe padded hPadReady hPadRawN hPadOutput hRoot
      le_rfl hPaddedTable le_rfl hOBefore
  have hValue : readMatrix result.memory output n = readMatrix s.memory a n*readMatrix s.memory b n := by
    rw [hResult,hPaddedA,hPaddedB,NLAFixedRankMatrixRecursion.zeroPad_mul,NLAFixedRankMatrixRecursion.crop_zeroPad]
  have hTrace : ChainExecution (rootSources scheme) s (initTicks+padTicks+coreTicks) result := by
    rw [rootSources_split]
    exact NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append hInit hPadding) hCore
  have hExecute := chainExecution_compile hTrace [] [.halt] (programSize (rootSources scheme))
  have hNonempty : rootSources scheme ≠ [] := by simp [rootSources]
  simp only [if_neg hNonempty,List.length_nil,Nat.zero_add,List.nil_append] at hExecute
  change execute (rootProgram scheme) (initTicks+padTicks+coreTicks) {s with pc := 0} =
    some {result with pc := programSize (rootSources scheme)} at hExecute
  have hStart : {s with pc := 0} = s := by rw [← hpc]
  rw [hStart] at hExecute
  have hSquare := Nat.mul_self_le_mul_self hNLe
  have hSmall : n ≤ N*N+1 := hNLe.trans (natural_le_square_succ N)
  have hClock : initTicks+padTicks+coreTicks ≤ nodeClock q R depth+100*N*N+3*depth+9*(R*q*q)+150 := by
    nlinarith only [hInitTicks,hPadTicks,hCoreTicks,hSquare,hSmall]
  refine ⟨initTicks+padTicks+coreTicks,{result with pc := programSize (rootSources scheme)},
    hExecute,root_halt_fetch scheme,rfl,hClock,hValue,?_,?_,?_⟩
  · intro x hOut hWork
    rcases hWork with hLow | hHigh
    · have hLowArena : x < arena := lt_of_lt_of_le hLow hTableArena
      exact (hCoreMemory x hOut (Or.inl hLowArena)).trans
        ((hPadMemory x (Or.inl hLowArena)).trans (hInitMemory x (Or.inl hLow)))
    · have hAfterAB : arena+4*N*N ≤ x := by
        change arena+16*N*N+3*depth ≤ x at hHigh
        nlinarith only [hHigh,Nat.zero_le (N*N)]
      have hAfterArena : arena ≤ x := by omega
      exact (hCoreMemory x hOut (Or.inr hHigh)).trans
        ((hPadMemory x (Or.inr hAfterAB)).trans (hInitMemory x (Or.inr hAfterArena)))
  · intro i hi
    exact (hCoreIndices i hi).trans
      ((hPadIndices i (by omega) (by omega)).trans (hInitIndices i hi))
  · intro i hi
    exact (hCoreRegisters i hi).trans ((hPadRegisters i hi).trans (hInitRegisters i hi))


def rootClock (q R n : ℕ) : ℕ :=
  let depth := Nat.clog q n
  let N := q^depth
  nodeClock q R depth+100*N*N+3*depth+9*(R*q*q)+150

def workspaceEnd (q R n a b output : ℕ) : ℕ :=
  rawEnd n a b output+3*(R*q*q)+16*(q^(Nat.clog q n))*(q^(Nat.clog q n))+3*Nat.clog q n

theorem rootProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n a b output : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hN : s.indices 1004 = n) (hA : s.indices 1005 = a)
    (hB : s.indices 1006 = b) (hOutput : s.indices 1007 = output) :
    ∃ ticks final, execute (embedProgram before (rootProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (rootProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (rootSources scheme) ∧ ticks ≤ rootClock q R n ∧
      readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < rawEnd n a b output ∨ workspaceEnd q R n a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let start : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
    rootProgram_correct scheme hq n a b output start rfl hN hA hB hOutput
  have hStart : relocateState before.length start = s := by
    cases s
    simp_all only [start,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length result,?_,?_,?_,ht,hValue,hMemory,hIndices,hRegisters⟩
  · have h := embedProgram_execute before (rootProgram scheme) after stop ticks start result he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (rootProgram scheme) after stop result hh
  · change before.length+result.pc = _
    rw [hp]

theorem rootClock_rank_power_bound (q R n : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R) :
    rootClock q R n ≤
      (271+9*(R*q*q)+(Nat.clog q n)*(NLAUniformMatrixRuntime.overheadConstant q R+3))*R^(Nat.clog q n) := by
  let depth := Nat.clog q n
  have hNode := NLAUniformMatrixRuntime.nodeClock_rank_power_bound q R depth hq hRank
  have hSquare := NLAUniformMatrixRuntime.radix_square_le_rank_power q R depth hRank
  have hR : 0 < R := by nlinarith only [hq,hRank]
  have hPower : 1 ≤ R^depth := Nat.one_le_pow _ _ hR
  have hScale := Nat.mul_le_mul_left 100 hSquare
  have hConstant := Nat.mul_le_mul_left (3*depth+9*(R*q*q)+150) hPower
  unfold rootClock
  change nodeClock q R depth+100*(q^depth)*(q^depth)+3*depth+9*(R*q*q)+150 ≤ _
  nlinarith only [hNode,hScale,hConstant]

theorem rank_exponent_positive (q R : ℕ) (ω : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^ω) : 0 < ω := by
  have hqOne : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqPos : (0:ℝ) < q := by linarith
  have hLogq : 0 < Real.log (q:ℝ) := Real.log_pos hqOne
  have hR : (1:ℝ) ≤ R := by
    have hNat : 1 ≤ R := by nlinarith only [hq,hRank]
    exact_mod_cast hNat
  have hRPos : (0:ℝ) < R := by linarith
  have hLogR : 0 ≤ Real.log (R:ℝ) := Real.log_nonneg hR
  have hLogGap := (Real.lt_rpow_iff_log_lt hRPos hqPos).1 hGap
  by_contra hNot
  have hProduct := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hNot) hLogq.le
  linarith

/-- Every term of the actual arbitrary-size clock, including root preparation,
is absorbed in the strict finite-rank exponent; n0 uses max(1,n). -/
theorem rootClock_exponent_bound (q R : ℕ) (ω : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^ω) :
    ∃ C > 0, ∀ n : ℕ, (rootClock q R n : ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω := by
  have hR : (0:ℝ) < R := by
    have hNat : 0 < R := by nlinarith only [hq,hRank]
    exact_mod_cast hNat
  have hω : 0 < ω := rank_exponent_positive q R ω hq hRank hGap
  obtain ⟨C,hC,hDepth⟩ := NLAUniformMatrixRuntime.linear_factor_rank_slack
    (271+9*(R*q*q)) (NLAUniformMatrixRuntime.overheadConstant q R+3) R ((q:ℝ)^ω)
    (by positivity) (by positivity) hR hGap
  refine ⟨C*(q:ℝ)^ω,by positivity,?_⟩
  intro n
  let depth := Nat.clog q n
  have hNat := rootClock_rank_power_bound q R n hq hRank
  have hReal : (rootClock q R n : ℝ) ≤
      (((271+9*(R*q*q) : ℕ):ℝ)+(depth:ℝ)*((NLAUniformMatrixRuntime.overheadConstant q R+3 : ℕ):ℝ))*(R:ℝ)^depth := by
    exact_mod_cast hNat
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hReal
  have hNodeBound := hReal.trans (hDepth depth)
  have hDepthBound : (rootClock q R n : ℝ) ≤ C*((q:ℝ)^depth)^ω := by
    simpa only [Real.rpow_pow_comm (Nat.cast_nonneg q)] using hNodeBound
  have hCapNat := (NLAFixedRankMatrixRecursion.paddedOrder_lt q n hq).le
  unfold NLAFixedRankMatrixRecursion.paddedOrder at hCapNat
  have hCap : (q:ℝ)^depth ≤ (q:ℝ)*((max 1 n : ℕ):ℝ) := by exact_mod_cast hCapNat
  have hPower := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (q:ℝ)^depth) hCap hω.le
  calc
    (rootClock q R n : ℝ) ≤ C*((q:ℝ)^depth)^ω := hDepthBound
    _ ≤ C*((q:ℝ)*((max 1 n : ℕ):ℝ))^ω := mul_le_mul_of_nonneg_left hPower hC.le
    _ = (C*(q:ℝ)^ω)*((max 1 n : ℕ):ℝ)^ω := by
      rw [Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg (max 1 n))]
      ring

theorem rootProgram_fast {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (ω : ℝ)
    (hq : 2 ≤ q) (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^ω) :
    ∃ C > 0, ∀ (n a b output : ℕ) (s : MachineState),
      s.pc = 0 → s.indices 1004 = n → s.indices 1005 = a → s.indices 1006 = b → s.indices 1007 = output →
      ∃ ticks final, execute (rootProgram scheme) ticks s = some final ∧ Halted (rootProgram scheme) final ∧
        readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
        (ticks:ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω ∧
        (∀ x, (x < output ∨ output+2*n*n ≤ x) →
          (x < rawEnd n a b output ∨ workspaceEnd q R n a b output ≤ x) → final.memory x = s.memory x) ∧
        (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
        (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨C,hC,hClock⟩ := rootClock_exponent_bound q R ω hq hRank hGap
  refine ⟨C,hC,?_⟩
  intro n a b output s hpc hN hA hB hOutput
  obtain ⟨ticks,final,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
    rootProgram_correct scheme hq n a b output s hpc hN hA hB hOutput
  have hTicks : (ticks:ℝ) ≤ (rootClock q R n : ℝ) := by exact_mod_cast ht
  exact ⟨ticks,final,he,hh,hValue,hTicks.trans (hClock n),hMemory,hIndices,hRegisters⟩

theorem exists_positive_rank_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 0 < ω ∧ ω < p ∧ (R:ℝ) < (q:ℝ)^ω := by
  have hqOne : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqPos : (0:ℝ) < q := by linarith
  have hLog : 0 < Real.log (q:ℝ) := Real.log_pos hqOne
  have hR : (0:ℝ) < R := by
    have hNat : 0 < R := by nlinarith only [hq,hRank]
    exact_mod_cast hNat
  have hLogGap := (Real.lt_rpow_iff_log_lt hR hqPos).1 hGap
  let L := Real.log (R:ℝ)/Real.log (q:ℝ)
  have hL : L < p := (div_lt_iff₀ hLog).2 hLogGap
  let ω := (L+p)/2
  have hω : ω < p := by dsimp [ω]; linarith
  have hNewGap : (R:ℝ) < (q:ℝ)^ω := by
    apply (Real.lt_rpow_iff_log_lt hR hqPos).2
    apply (div_lt_iff₀ hLog).1
    change L < ω
    dsimp [ω]
    linarith
  exact ⟨ω,rank_exponent_positive q R ω hq hRank hNewGap,hω,hNewGap⟩

/-- The program is chosen BEFORE all runtime dimensions and initial memories.
A fixed rational rank certificate below p yields an actual uniform RAM program
with a fixed strictly smaller exponent; no nonuniform program family is used. -/
theorem exists_uniform_fast_matrix_program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (p : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ program : Program, ∃ ω, 0 < ω ∧ ω < p ∧ ∃ C > 0,
      ∀ (n a b output : ℕ) (s : MachineState),
      s.pc = 0 → s.indices 1004 = n → s.indices 1005 = a → s.indices 1006 = b → s.indices 1007 = output →
      ∃ ticks final, execute program ticks s = some final ∧ Halted program final ∧
        readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
        (ticks:ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω ∧
        (∀ x, (x < output ∨ output+2*n*n ≤ x) →
          (x < rawEnd n a b output ∨ workspaceEnd q R n a b output ≤ x) → final.memory x = s.memory x) ∧
        (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
        (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ω,hωPositive,hω,hNewGap⟩ := exists_positive_rank_exponent q R p hq hRank hGap
  obtain ⟨C,hC,hBound⟩ := rootProgram_fast scheme ω hq hRank hNewGap
  exact ⟨rootProgram scheme,ω,hωPositive,hω,C,hC,hBound⟩

end NLAUniformMatrixRoot

