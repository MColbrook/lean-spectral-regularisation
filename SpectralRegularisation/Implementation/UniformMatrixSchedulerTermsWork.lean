module

public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

noncomputable section

namespace NLAUniformMatrixSchedulerTerms

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement

/-! Continuation of the frozen scheduler foundation. Full recursive matrix
correctness, root preparation and the uniform runtime bound remain open. -/

theorem readMatrix_congr (left right : ℕ → ℝ) (base n : ℕ)
    (hWords : ∀ j < 2 * n * n, left (base + j) = right (base + j)) :
    readMatrix left base n = readMatrix right base n := by
  ext r c
  have hIndex := rowMajor_lt n r.val c.val r.isLt c.isLt
  change Complex.mk (left (base + 2 * (n * r.val + c.val)))
    (left (base + 2 * (n * r.val + c.val) + 1)) =
      Complex.mk (right (base + 2 * (n * r.val + c.val)))
        (right (base + 2 * (n * r.val + c.val) + 1))
  rw [hWords _ (by nlinarith)]
  have hOdd : base + 2 * (n * r.val + c.val) + 1 = base + (2 * (n * r.val + c.val) + 1) := by omega
  rw [hOdd, hWords _ (by nlinarith)]

theorem readMatrix_after_frame (left right : ℕ → ℝ) (base n start count : ℕ)
    (hWords : ∀ a, a < start ∨ start + count ≤ a → left a = right a)
    (hAfter : start + count ≤ base) : readMatrix left base n = readMatrix right base n := by
  apply readMatrix_congr
  intro j hj
  exact hWords _ (Or.inr (by omega))

/-- Concatenating source-kernel lists preserves every fixed jump label. The
right list is nonempty, so the left list's final charged stop reaches its first
instruction, without a synthetic call or a dynamic PC. -/
theorem chainCode_append_right (left right : List Program) (hRight : right ≠ [])
    (start nextPC : ℕ) :
    chainCode (left ++ right) start nextPC =
      chainCode left start (start + programSize left) ++
        chainCode right (start + programSize left) nextPC := by
  induction left generalizing start with
  | nil => simp [chainCode, programSize]
  | cons source rest ih =>
    have hRest : rest ++ right ≠ [] := by simp [hRight]
    cases rest with
    | nil => simp [chainCode, programSize, hRight, Nat.add_assoc]
    | cons nextSource more =>
      change source.map (relocateInstruction start (.copy 0 0 (start + source.length))) ++
        chainCode ((nextSource :: more) ++ right) (start + source.length) nextPC =
          source.map (relocateInstruction start (.copy 0 0 (start + source.length))) ++
            chainCode (nextSource :: more) (start + source.length)
              (start + programSize (source :: nextSource :: more)) ++
            chainCode right (start + programSize (source :: nextSource :: more)) nextPC
      have hSize : start + programSize (source :: nextSource :: more) =
          (start + source.length) + programSize (nextSource :: more) := by
        simp [programSize, Nat.add_assoc]
      rw [hSize, ih]
      simp [List.append_assoc]

def childBufferSources : List Program := [
  blockAddressProgram 70 1001 64 8 0 0,
  zeroChildInputsSetup, NLAMemoryZero.zeroProgram]

theorem childBufferSources_size : programSize childBufferSources = 27 := by
  simp [programSize, childBufferSources, blockAddressProgram_length,
    zeroChildInputsSetup, NLAMemoryZero.zeroProgram_length]

/-- The actual child A/B buffers are cleared from arbitrary old memory. This
stage derives their zero matrices and preserves all memory outside the buffer. -/
theorem childBufferSources_trace (n m base : ℕ) (s : MachineState)
    (hN : s.indices 64 = n) (hM : s.indices 66 = m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) :
    ∃ ticks final, ChainExecution childBufferSources s ticks final ∧
      ticks ≤ 16 * m * m + 24 ∧ final.indices 70 = base + 8 * n * n ∧
      readMatrix final.memory (base + 8 * n * n) m = 0 ∧
      readMatrix final.memory (base + 8 * n * n + 2 * m * m) m = 0 ∧
      (∀ a, a < base + 8 * n * n ∨ base + 8 * n * n + 4 * m * m ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i = 64 ∨ i = 65 ∨ i = 66 ∨ 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let addressed := blockAddressOutcome {s with pc := 0} 70 1001 64 8 0 0
  have hAddress := blockAddress_execute 70 1001 64 8 0 0 {s with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 70 1001 64 8 0 0) 12 {s with pc := 0} = some addressed at hAddress
  have hAddressHalt : Halted (blockAddressProgram 70 1001 64 8 0 0) addressed := by
    simp [Halted, addressed, blockAddressOutcome, blockAddressProgram]
  have hAddressPointer : addressed.indices 70 = base + 8 * n * n := by
    simp [addressed, blockAddressOutcome, hN, hBase]
    ring
  have hAddressM : addressed.indices 66 = m := by simp [addressed, blockAddressOutcome, hM]
  have hAddressZero : addressed.indices 1011 = 0 := by simp [addressed, blockAddressOutcome, hZero]
  let counted := childZeroReady {addressed with pc := 0}
  have hCount := zeroChildInputsSetup_execute {addressed with pc := 0} rfl hAddressZero
  change execute zeroChildInputsSetup 4 {addressed with pc := 0} = some counted at hCount
  have hCountHalt : Halted zeroChildInputsSetup counted := by
    simp [Halted, counted, childZeroReady, zeroChildInputsSetup]
  have hCountWords : counted.indices 0 = 4 * m * m := by
    simp [counted, childZeroReady, hAddressM]
    ring
  have hCountPointer : counted.indices 16 = base + 8 * n * n := by
    simpa [counted, childZeroReady] using hAddressPointer
  obtain ⟨zeroTicks, cleared, hClear, hClearHalt, hClearPC, hClearTicks, hZeros, hMemory,
      hCountOut, hEndPointer, hClearIndices, hClearRegisters⟩ :=
    NLAMemoryZero.zeroProgram_correct (4 * m * m) (base + 8 * n * n)
      {counted with pc := 0} rfl hCountWords hCountPointer
  have hTrace : ChainExecution childBufferSources s
      (12 + 1 + (4 + 1 + (zeroTicks + 1 + 0))) cleared := by
    unfold childBufferSources
    refine ChainExecution.cons _ _ _ _ _ _ _ hAddress hAddressHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hCount hCountHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hClear hClearHalt ?_
    exact ChainExecution.nil cleared
  refine ⟨_, cleared, hTrace, by nlinarith, ?_, ?_, ?_, hMemory, ?_, ?_⟩
  · rw [hClearIndices 70 (by decide)]
    simpa [counted, childZeroReady] using hAddressPointer
  · apply readMatrix_zero
    intro j hj
    exact hZeros j (by nlinarith)
  · apply readMatrix_zero
    intro j hj
    have hIndex : 2 * m * m + j < 4 * m * m := by nlinarith
    have hAddressEq : base + 8 * n * n + 2 * m * m + j = base + 8 * n * n + (2 * m * m + j) := by omega
    rw [hAddressEq]
    exact hZeros _ hIndex
  · intro i hi
    rw [hClearIndices i (by omega)]
    simp [counted, childZeroReady, addressed, blockAddressOutcome,
      Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 16),
      Function.update_of_ne (by omega : i ≠ 70), Function.update_of_ne (by omega : i ≠ 71),
      Function.update_of_ne (by omega : i ≠ 72), Function.update_of_ne (by omega : i ≠ 73)]
  · intro i hi
    exact hClearRegisters i hi

def prepareRestSources (q R : ℕ) : List Program :=
  fixedBlockSources q (childTermSources q R 0) ++
    fixedBlockSources q (childTermSources q R 1) ++
      [NLANaturalFrameMarshalling.metadataCopyProgram 3 64 8,
        stackPointerSetup, NLANaturalStackFrames.pushProgram 3, childEnterSetup]

theorem prepareRestSources_nonempty (q R : ℕ) : prepareRestSources q R ≠ [] := by
  simp [prepareRestSources]

theorem prepareSources_split (q R : ℕ) : prepareSources q R = childBufferSources ++ prepareRestSources q R := by
  simp [prepareSources, childBufferSources, prepareRestSources, List.append_assoc]

/-- Child-buffer initialization executes in the full controller, ending at the
actual following term/marshalling instruction. No prepared-child-array premise
is supplied; both arrays are the result of actual zero stores. -/
theorem core_child_buffers_execute (q R n m base : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 4) (hN : s.indices 64 = n) (hM : s.indices 66 = m)
    (hBase : s.indices 1001 = base) (hZero : s.indices 1011 = 0) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧
      final.pc = coreLabel q R 4 + 27 ∧ ticks ≤ 16 * m * m + 24 ∧
      final.indices 70 = base + 8 * n * n ∧
      readMatrix final.memory (base + 8 * n * n) m = 0 ∧
      readMatrix final.memory (base + 8 * n * n + 2 * m * m) m = 0 ∧
      (∀ a, a < base + 8 * n * n ∨ base + 8 * n * n + 4 * m * m ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i = 64 ∨ i = 65 ∨ i = 66 ∨ 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, result, hTrace, ht, hChild, hA, hB, hMemory, hIndices, hRegisters⟩ :=
    childBufferSources_trace n m base s hN hM hBase hZero
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 4
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[4]'(by simp [coreParts_length]) = chainFragment (prepareSources q R) 0 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode (prepareSources q R) (coreLabel q R 4) (coreLabel q R 0) ++ after at hProgram
  change before.length = coreLabel q R 4 at hLength
  rw [← hLength, prepareSources_split,
    chainCode_append_right childBufferSources (prepareRestSources q R) (prepareRestSources_nonempty q R),
    childBufferSources_size] at hProgram
  let suffix := chainCode (prepareRestSources q R) (before.length + 27) (coreLabel q R 0) ++ after
  have hWhole : coreProgram q R =
      before ++ chainCode childBufferSources before.length (before.length + 27) ++ suffix := by
    simpa [suffix, List.append_assoc] using hProgram
  have he := chainExecution_compile hTrace before suffix (before.length + 27)
  have hNonempty : childBufferSources ≠ [] := by simp [childBufferSources]
  simp only [if_neg hNonempty] at he
  rw [← hWhole] at he
  have hStart : {s with pc := before.length} = s := by rw [hLength, ← hpc]
  rw [hStart] at he
  refine ⟨ticks, {result with pc := before.length + 27}, he, ?_, ht, hChild, hA, hB,
    hMemory, hIndices, hRegisters⟩
  exact congrArg (fun k => k + 27) hLength
def callSources : List Program := [
  NLANaturalFrameMarshalling.metadataCopyProgram 3 64 8,
  stackPointerSetup, NLANaturalStackFrames.pushProgram 3, childEnterSetup]

theorem callSources_size : programSize callSources = 22 := by
  simp [programSize, callSources, NLANaturalFrameMarshalling.metadataCopyProgram_length,
    stackPointerSetup, NLANaturalStackFrames.pushProgram_length, childEnterSetup]

/-- Actual fixed-size recursive-call bookkeeping. Parent dimension/rank/child
size are copied, cast and stored into three ordinary real words; the absolute
arena and stack pointers are never serialized. All22 instructions are charged. -/
theorem callSources_trace (n rank m cursor child : ℕ) (s : MachineState)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank) (hM : s.indices 66 = m)
    (hCursor : s.indices 1000 = cursor) (hChild : s.indices 70 = child) (hZero : s.indices 1011 = 0) :
    ∃ final, ChainExecution callSources s 22 final ∧
      final.indices 1000 = cursor + 3 ∧ final.indices 1001 = child ∧
      final.indices 64 = m ∧ final.indices 65 = rank ∧ final.indices 66 = m ∧
      final.memory cursor = (n : ℝ) ∧ final.memory (cursor + 1) = (rank : ℝ) ∧
      final.memory (cursor + 2) = (m : ℝ) ∧
      (∀ a, a < cursor ∨ cursor + 3 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → i ≠ 1000 → i ≠ 1001 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨copied, hCopy, hCopyHalt, hCopyPC, hCopyWords, hCopyIndices, hCopyMemory, hCopyRegisters⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_correct 3 64 8 {s with pc := 0}
      (by decide) (by decide) (Or.inl (by decide)) rfl
  have hCopyHigh : ∀ i, 11 ≤ i → copied.indices i = s.indices i := by
    intro i hi
    exact hCopyIndices i (Or.inr (by omega)) (by omega)
  have hCopyN : copied.indices 8 = n := by simpa [hN] using hCopyWords 0 (by decide)
  have hCopyRank : copied.indices 9 = rank := by simpa [hRank] using hCopyWords 1 (by decide)
  have hCopyM : copied.indices 10 = m := by simpa [hM] using hCopyWords 2 (by decide)
  have hCopyCursor : copied.indices 1000 = cursor := (hCopyHigh _ (by decide)).trans hCursor
  have hCopyZero : copied.indices 1011 = 0 := (hCopyHigh _ (by decide)).trans hZero
  let pointed := stackPointerReady {copied with pc := 0}
  have hPoint := stackPointerSetup_execute {copied with pc := 0} rfl hCopyZero
  change execute stackPointerSetup 1 {copied with pc := 0} = some pointed at hPoint
  have hPointHalt : Halted stackPointerSetup pointed := by
    simp [Halted, pointed, stackPointerReady, stackPointerSetup]
  have hPointPointer : pointed.indices 5 = cursor := by simp [pointed, stackPointerReady, hCopyCursor]
  have hPointN : pointed.indices 8 = n := by simp [pointed, stackPointerReady, hCopyN]
  have hPointRank : pointed.indices 9 = rank := by simp [pointed, stackPointerReady, hCopyRank]
  have hPointM : pointed.indices 10 = m := by simp [pointed, stackPointerReady, hCopyM]
  have hPointHigh : ∀ i, 11 ≤ i → pointed.indices i = s.indices i := by
    intro i hi
    simpa [pointed, stackPointerReady, Function.update_of_ne (by omega : i ≠ 5)] using hCopyHigh i hi
  obtain ⟨pushed, hPush, hPushHalt, hPushPC, hPushPointer, hPushWords, hPushMemory,
      hPushIndices, hPushRegisters⟩ := NLANaturalStackFrames.pushProgram_correct 3 cursor {pointed with pc := 0} rfl hPointPointer
  have hPushHigh : ∀ i, 11 ≤ i → pushed.indices i = s.indices i := by
    intro i hi
    exact (hPushIndices i (by omega) (by omega)).trans (hPointHigh i hi)
  have hPushM : pushed.indices 66 = m := (hPushHigh _ (by decide)).trans hM
  have hPushRank : pushed.indices 65 = rank := (hPushHigh _ (by decide)).trans hRank
  have hPushChild : pushed.indices 70 = child := (hPushHigh _ (by decide)).trans hChild
  have hPushZero : pushed.indices 1011 = 0 := (hPushHigh _ (by decide)).trans hZero
  let entered := childEnterReady {pushed with pc := 0}
  have hEnter := childEnterSetup_execute {pushed with pc := 0} rfl hPushZero
  change execute childEnterSetup 3 {pushed with pc := 0} = some entered at hEnter
  have hEnterHalt : Halted childEnterSetup entered := by simp [Halted, entered, childEnterReady, childEnterSetup]
  have hTrace : ChainExecution callSources s 22 entered := by
    unfold callSources
    change ChainExecution _ s (4 + 1 + (1 + 1 + (10 + 1 + (3 + 1 + 0)))) entered
    refine ChainExecution.cons _ _ _ _ _ _ _ hCopy hCopyHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hPoint hPointHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hPush hPushHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hEnter hEnterHalt ?_
    exact ChainExecution.nil entered
  refine ⟨entered, hTrace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [entered, childEnterReady] using hPushPointer
  · simp [entered, childEnterReady, hPushChild]
  · simp [entered, childEnterReady, hPushM]
  · simp [entered, childEnterReady, hPushRank]
  · simp [entered, childEnterReady, hPushM]
  · simpa [entered, childEnterReady, hPointN] using hPushWords 0 (by decide)
  · simpa [entered, childEnterReady, hPointRank] using hPushWords 1 (by decide)
  · simpa [entered, childEnterReady, hPointM] using hPushWords 2 (by decide)
  · intro a ha
    simpa [entered, childEnterReady, pointed, stackPointerReady, hCopyMemory] using hPushMemory a ha
  · intro i hi h1000 h1001
    simpa [entered, childEnterReady, Function.update_of_ne h1000,
      Function.update_of_ne h1001, Function.update_of_ne (by omega : i ≠ 64)] using hPushHigh i (by omega)
  · intro i hi
    simpa [entered, childEnterReady, pointed, stackPointerReady, hCopyRegisters] using
      hPushRegisters i (by omega)
def preCallSources (q R : ℕ) : List Program :=
  childBufferSources ++ fixedBlockSources q (childTermSources q R 0) ++
    fixedBlockSources q (childTermSources q R 1)

theorem preCallSources_size (q R : ℕ) : programSize (preCallSources q R) = 216 * q * q + 27 := by
  simp only [preCallSources, programSize_append, childBufferSources_size]
  rw [fixedBlockSources_size q (childTermSources q R 0) 108 (childTermSources_size q R 0),
    fixedBlockSources_size q (childTermSources q R 1) 108 (childTermSources_size q R 1)]
  ring

theorem prepareSources_call_split (q R : ℕ) : prepareSources q R = preCallSources q R ++ callSources := by
  simp [prepareSources, preCallSources, callSources, childBufferSources, List.append_assoc]

/-- The actual one shared recursive callsite inside the complete controller.
Its saved stage is ordinary rank data; every child enters the same fixed PC. -/
theorem core_call_execute (q R n rank m cursor child : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 4 + (216 * q * q + 27))
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank) (hM : s.indices 66 = m)
    (hCursor : s.indices 1000 = cursor) (hChild : s.indices 70 = child) (hZero : s.indices 1011 = 0) :
    ∃ final, execute (coreProgram q R) 22 s = some final ∧ final.pc = coreLabel q R 0 ∧
      final.indices 1000 = cursor + 3 ∧ final.indices 1001 = child ∧
      final.indices 64 = m ∧ final.indices 65 = rank ∧ final.indices 66 = m ∧
      final.memory cursor = (n : ℝ) ∧ final.memory (cursor + 1) = (rank : ℝ) ∧
      final.memory (cursor + 2) = (m : ℝ) ∧
      (∀ a, a < cursor ∨ cursor + 3 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → i ≠ 1000 → i ≠ 1001 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨result, hTrace, hCursorOut, hBaseOut, hNOut, hRankOut, hMOut,
      h0, h1, h2, hMemory, hIndices, hRegisters⟩ := callSources_trace n rank m cursor child s hN hRank hM hCursor hChild hZero
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 4
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[4]'(by simp [coreParts_length]) = chainFragment (prepareSources q R) 0 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode (prepareSources q R) (coreLabel q R 4) (coreLabel q R 0) ++ after at hProgram
  change before.length = coreLabel q R 4 at hLength
  rw [← hLength, prepareSources_call_split,
    chainCode_append_right (preCallSources q R) callSources (by simp [callSources])] at hProgram
  let expandedBefore := before ++ chainCode (preCallSources q R) before.length
    (before.length + programSize (preCallSources q R))
  have hExpandedLength : expandedBefore.length = before.length + programSize (preCallSources q R) := by
    simp [expandedBefore, chainCode_length, programSize]
  have hExpandedPC : expandedBefore.length = coreLabel q R 4 + (216 * q * q + 27) := by
    rw [hExpandedLength, hLength, preCallSources_size]
  have hWhole : coreProgram q R =
      expandedBefore ++ chainCode callSources expandedBefore.length (coreLabel q R 0) ++ after := by
    simpa [expandedBefore, hExpandedLength, List.append_assoc] using hProgram
  have he := chainExecution_compile hTrace expandedBefore after (coreLabel q R 0)
  have hNonempty : callSources ≠ [] := by simp [callSources]
  simp only [if_neg hNonempty] at he
  rw [← hWhole] at he
  have hStart : {s with pc := expandedBefore.length} = s := by rw [hExpandedPC, ← hpc]
  rw [hStart] at he
  exact ⟨{result with pc := coreLabel q R 0}, he, rfl, hCursorOut, hBaseOut, hNOut,
    hRankOut, hMOut, h0, h1, h2, hMemory, hIndices, hRegisters⟩
/-- Actual return bookkeeping, including decoding only the three saved local
values. The child result address is captured before metadata restoration; rank
is restored without any reinitialization. This stage performs no memory writes. -/
theorem popSources_trace (n rank m cursor parent : ℕ) (s : MachineState)
    (hM : s.indices 64 = m) (hBase : s.indices 1001 = parent + 8 * n * n)
    (hCursor : s.indices 1000 = cursor + 3) (hZero : s.indices 1011 = 0)
    (h0 : s.memory cursor = (n : ℝ)) (h1 : s.memory (cursor + 1) = (rank : ℝ))
    (h2 : s.memory (cursor + 2) = (m : ℝ)) :
    ∃ ticks final, ChainExecution popSources s ticks final ∧
      ticks ≤ 11 * NLANaturalStackFrames.decodeWork [n, rank, m] + 67 ∧
      final.indices 64 = n ∧ final.indices 65 = rank ∧ final.indices 66 = m ∧
      final.indices 1001 = parent ∧ final.indices 1000 = cursor ∧
      final.indices 70 = parent + 8 * n * n + 4 * m * m ∧ final.memory = s.memory ∧
      (∀ i, 74 ≤ i → i ≠ 1000 → i ≠ 1001 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  let addressed := blockAddressOutcome {s with pc := 0} 70 1001 64 4 0 0
  have hAddress := blockAddress_execute 70 1001 64 4 0 0 {s with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 70 1001 64 4 0 0) 12 {s with pc := 0} = some addressed at hAddress
  have hAddressHalt : Halted (blockAddressProgram 70 1001 64 4 0 0) addressed := by
    simp [Halted, addressed, blockAddressOutcome, blockAddressProgram]
  have hAddressChild : addressed.indices 70 = parent + 8 * n * n + 4 * m * m := by
    simp [addressed, blockAddressOutcome, hM, hBase]
    ring
  have hAddressCursor : addressed.indices 1000 = cursor + 3 := by simp [addressed, blockAddressOutcome, hCursor]
  have hAddressZero : addressed.indices 1011 = 0 := by simp [addressed, blockAddressOutcome, hZero]
  let pointed := stackPointerReady {addressed with pc := 0}
  have hPoint := stackPointerSetup_execute {addressed with pc := 0} rfl hAddressZero
  change execute stackPointerSetup 1 {addressed with pc := 0} = some pointed at hPoint
  have hPointHalt : Halted stackPointerSetup pointed := by simp [Halted, pointed, stackPointerReady, stackPointerSetup]
  have hPointPointer : pointed.indices 5 = cursor + 3 := by simp [pointed, stackPointerReady, hAddressCursor]
  have hWords : ∀ i < 3, pointed.memory (cursor + i) = ([n, rank, m].getD i 0 : ℝ) := by
    intro i hi
    interval_cases i
    · simpa [pointed, stackPointerReady, addressed, blockAddressOutcome] using h0
    · simpa [pointed, stackPointerReady, addressed, blockAddressOutcome] using h1
    · simpa [pointed, stackPointerReady, addressed, blockAddressOutcome] using h2
  obtain ⟨popTicks, popped, hPop, hPopHalt, hPopTicks, hPopPC, hPopPointer, hPopMemory,
      hPopWords, hPopIndices, hPopRegisters⟩ :=
    NLANaturalStackFrames.popProgram_correct 3 cursor [n, rank, m] {pointed with pc := 0}
      (by rfl) rfl hPointPointer hWords
  have hPopN : popped.indices 8 = n := by simpa using hPopWords 0 (by decide)
  have hPopRank : popped.indices 9 = rank := by simpa using hPopWords 1 (by decide)
  have hPopM : popped.indices 10 = m := by simpa using hPopWords 2 (by decide)
  obtain ⟨restored, hRestore, hRestoreHalt, hRestorePC, hRestoreWords, hRestoreIndices,
      hRestoreMemory, hRestoreRegisters⟩ := NLANaturalFrameMarshalling.metadataCopyProgram_correct
    3 8 64 {popped with pc := 0} (by decide) (by decide) (Or.inr (by decide)) rfl
  have hRestoreN : restored.indices 64 = n := by simpa [hPopN] using hRestoreWords 0 (by decide)
  have hRestoreRank : restored.indices 65 = rank := by simpa [hPopRank] using hRestoreWords 1 (by decide)
  have hRestoreM : restored.indices 66 = m := by simpa [hPopM] using hRestoreWords 2 (by decide)
  have hRestoreFrame : ∀ i, 67 ≤ i → restored.indices i = addressed.indices i := by
    intro i hi
    rw [hRestoreIndices i (Or.inr (by omega)) (by omega), hPopIndices i (by omega)]
    simp [pointed, stackPointerReady, Function.update_of_ne (by omega : i ≠ 5)]
  have hRestoreBase : restored.indices 1001 = parent + 8 * n * n := by
    rw [hRestoreFrame 1001 (by decide)]
    simp [addressed, blockAddressOutcome, hBase]
  have hRestoreZero : restored.indices 1011 = 0 := by
    rw [hRestoreFrame 1011 (by decide)]
    simp [addressed, blockAddressOutcome, hZero]
  have hRestoreChild : restored.indices 70 = parent + 8 * n * n + 4 * m * m :=
    (hRestoreFrame 70 (by decide)).trans hAddressChild
  have hRestorePointer : restored.indices 5 = cursor := by
    rw [hRestoreIndices 5 (Or.inl (by decide)) (by decide)]
    exact hPopPointer
  let recovered := recoveredParent {restored with pc := 0}
  have hRecover := recoverParentSetup_execute {restored with pc := 0} rfl hRestoreZero
  change execute recoverParentSetup 5 {restored with pc := 0} = some recovered at hRecover
  have hRecoverHalt : Halted recoverParentSetup recovered := by
    simp [Halted, recovered, recoveredParent, recoverParentSetup]
  have hTrace : ChainExecution popSources s
      (12 + 1 + (1 + 1 + (popTicks + 1 + (4 + 1 + (5 + 1 + 0))))) recovered := by
    unfold popSources
    refine ChainExecution.cons _ _ _ _ _ _ _ hAddress hAddressHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hPoint hPointHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hPop hPopHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hRestore hRestoreHalt ?_
    refine ChainExecution.cons _ _ _ _ _ _ _ hRecover hRecoverHalt ?_
    exact ChainExecution.nil recovered
  refine ⟨_, recovered, hTrace, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [recovered, recoveredParent, hRestoreN]
  · simp [recovered, recoveredParent, hRestoreRank]
  · simp [recovered, recoveredParent, hRestoreM]
  · have hOffset : n * n * 8 = 8 * n * n := by ring
    simp [recovered, recoveredParent, hRestoreN, hRestoreBase, hOffset]
  · simpa [recovered, recoveredParent] using hRestorePointer
  · simpa [recovered, recoveredParent] using hRestoreChild
  · change restored.memory = s.memory
    rw [hRestoreMemory, hPopMemory]
    rfl
  · intro i hi h1000 h1001
    change (recoveredParent {restored with pc := 0}).indices i = s.indices i
    simp only [recoveredParent, Function.update_of_ne h1000, Function.update_of_ne h1001,
      Function.update_of_ne (by omega : i ≠ 71), Function.update_of_ne (by omega : i ≠ 72)]
    rw [hRestoreFrame i (by omega)]
    simp [addressed, blockAddressOutcome, Function.update_of_ne (by omega : i ≠ 70),
      Function.update_of_ne (by omega : i ≠ 71), Function.update_of_ne (by omega : i ≠ 72),
      Function.update_of_ne (by omega : i ≠ 73)]
  · intro i hi
    change restored.registers i = s.registers i
    rw [hRestoreRegisters]
    simpa [pointed, stackPointerReady, addressed, blockAddressOutcome] using hPopRegisters i hi
theorem core_pop_execute (q R n rank m cursor parent : ℕ) (s : MachineState)
    (hpc : s.pc = coreLabel q R 6) (hM : s.indices 64 = m)
    (hBase : s.indices 1001 = parent + 8 * n * n) (hCursor : s.indices 1000 = cursor + 3)
    (hZero : s.indices 1011 = 0) (h0 : s.memory cursor = (n : ℝ))
    (h1 : s.memory (cursor + 1) = (rank : ℝ)) (h2 : s.memory (cursor + 2) = (m : ℝ)) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧ final.pc = coreLabel q R 7 ∧
      ticks ≤ 11 * NLANaturalStackFrames.decodeWork [n, rank, m] + 67 ∧
      final.indices 64 = n ∧ final.indices 65 = rank ∧ final.indices 66 = m ∧
      final.indices 1001 = parent ∧ final.indices 1000 = cursor ∧
      final.indices 70 = parent + 8 * n * n + 4 * m * m ∧ final.memory = s.memory ∧
      (∀ i, 74 ≤ i → i ≠ 1000 → i ≠ 1001 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, result, hTrace, ht, hn, hr, hm, hb, hc, ha, hMemory, hIndices, hRegisters⟩ :=
    popSources_trace n rank m cursor parent s hM hBase hCursor hZero h0 h1 h2
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 6
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[6]'(by simp [coreParts_length]) = chainFragment popSources 7 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode popSources (coreLabel q R 6) (coreLabel q R 7) ++ after at hProgram
  change before.length = coreLabel q R 6 at hLength
  have he := chainExecution_compile hTrace before after (coreLabel q R 7)
  have hNonempty : popSources ≠ [] := by simp [popSources]
  simp only [if_neg hNonempty] at he
  have hStart : {s with pc := before.length} = s := by rw [hLength, ← hpc]
  rw [hStart, hLength, ← hProgram] at he
  exact ⟨ticks, {result with pc := coreLabel q R 7}, he, rfl, ht, hn, hr, hm, hb, hc, ha,
    hMemory, hIndices, hRegisters⟩

/-- A coarse bound sufficient for local recursion-node overhead. It depends on
saved values themselves, never on an absolute/global arena address. -/
theorem clog_two_succ_le (x : ℕ) : Nat.clog 2 (x + 1) ≤ x := by
  apply Nat.clog_le_of_le_pow
  induction x with
  | zero => norm_num
  | succ x ih =>
    rw [pow_succ]
    omega

theorem three_field_decodeWork_le (n rank m : ℕ) :
    NLANaturalStackFrames.decodeWork [n, rank, m] ≤ n + rank + m := by
  have hn := clog_two_succ_le n
  have hr := clog_two_succ_le rank
  have hm := clog_two_succ_le m
  simp only [NLANaturalStackFrames.decodeWork, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem pop_clock_quadratic (n rank m R ticks : ℕ) (hRank : rank ≤ R) (hM : m ≤ n)
    (hTicks : ticks ≤ 11 * NLANaturalStackFrames.decodeWork [n, rank, m] + 67) :
    ticks ≤ (11 * R + 89) * (n * n + 1) := by
  have hDecode := three_field_decodeWork_le n rank m
  have hSquare : n ≤ n * n + 1 := by nlinarith
  have hConst : 11 * R + 67 ≤ (11 * R + 67) * (n * n + 1) := by
    simpa using Nat.mul_le_mul_left (11 * R + 67) (show 1 ≤ n * n + 1 by omega)
  calc
    ticks ≤ 22 * n + (11 * R + 67) := by omega
    _ ≤ 22 * (n * n + 1) + (11 * R + 67) * (n * n + 1) := by nlinarith
    _ = (11 * R + 89) * (n * n + 1) := by ring
end NLAUniformMatrixSchedulerTerms
