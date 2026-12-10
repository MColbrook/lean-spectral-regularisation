module

public import SpectralRegularisation.Implementation.UniformPositiveInverseProgramWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseOperations
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram
open NLAMatrixMemoryRefinement NLAPositiveInverseLayout

structure Controls (n d stage base stack depth : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 1100 = n
  child : s.indices 1102 = d
  stage : s.indices 1101 = stage
  square : s.indices 1070 = n*n
  base : s.indices 1200 = base
  cursor : s.indices 1201 = stack
  depth : s.indices 1202 = depth
  zero : s.indices 1110 = 0
  one : s.indices 1111 = 1
  two : s.indices 1112 = 2

theorem Controls.with_pc {n d stage base stack depth : ℕ} {s : MachineState}
    (h : Controls n d stage base stack depth s) (pc : ℕ) :
    Controls n d stage base stack depth {s with pc := pc} := by
  rcases h with ⟨hn,hd,hs,hq,hb,hc,hdepth,h0,h1,h2⟩
  exact ⟨hn,hd,hs,hq,hb,hc,hdepth,h0,h1,h2⟩

theorem Controls.transfer {n d stage base stack depth : ℕ} {s t : MachineState}
    (h : Controls n d stage base stack depth s)
    (hi : ∀ i, 1063 ≤ i → i ≠ 1072 → t.indices i = s.indices i) :
    Controls n d stage base stack depth t := by
  constructor
  · exact (hi 1100 (by decide) (by decide)).trans h.dimension
  · exact (hi 1102 (by decide) (by decide)).trans h.child
  · exact (hi 1101 (by decide) (by decide)).trans h.stage
  · exact (hi 1070 (by decide) (by decide)).trans h.square
  · exact (hi 1200 (by decide) (by decide)).trans h.base
  · exact (hi 1201 (by decide) (by decide)).trans h.cursor
  · exact (hi 1202 (by decide) (by decide)).trans h.depth
  · exact (hi 1110 (by decide) (by decide)).trans h.zero
  · exact (hi 1111 (by decide) (by decide)).trans h.one
  · exact (hi 1112 (by decide) (by decide)).trans h.two

theorem slot_value (target offset : ℕ) (s : MachineState) :
    (run (slotAssignments target offset) s).indices target =
      s.indices 1200+offset*s.indices 1070 := by
  simp [slotAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem slot_frame (target offset : ℕ) (s : MachineState) (i : ℕ)
    (hTarget : i ≠ target) (hScratch : i ≠ 1072) :
    (run (slotAssignments target offset) s).indices i = s.indices i := by
  apply run_index_outside
  simp [slotAssignments,destination,hTarget,hScratch]

theorem dimensions_values (parent : Bool) (n d : ℕ) (s : MachineState)
    (hn : s.indices 1100 = n) (hd : s.indices 1102 = d) (hz : s.indices 1110 = 0) :
    (run (dimensionAssignments parent) s).indices 0 = d ∧
      (run (dimensionAssignments parent) s).indices 20 = (if parent then n else d) ∧
      (run (dimensionAssignments parent) s).indices 66 = d := by
  cases parent <;> simp [dimensionAssignments,run,applyAssignment,value,destination,hn,hd,hz]

/-- The internal entry really computes its half-order by the fixed natural
quotient program, then initializes the relative stage/dimension controls. -/
theorem internal_entry {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d base stack depth : ℕ) (hd : 1 ≤ d) (hn : n = 2*d) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 1100 = n) (hBase : s.indices 1200 = base)
    (hStack : s.indices 1201 = stack) (hDepth : s.indices 1202 = depth) :
    ∃ final, execute (inverseProgram scheme) (3*d+17) s = some final ∧
      final.pc = address scheme 2 ∧ Controls n d 0 base stack depth final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) := by
  let ready := entryReady scheme s
  have hEntry := entry_execute scheme s hpc
  have hEntryPc : ready.pc = address scheme 1 := by simp [ready,entryReady,hN,hn];omega
  have readyIndex (i : ℕ) (h0 : i ≠ 1110) (h1 : i ≠ 1111) (h2 : i ≠ 1112) (h4 : i ≠ 1114) :
      ready.indices i = s.indices i := by simp [ready,entryReady,h0,h1,h2,h4]
  let arguments := run quotientSetup {ready with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct quotientSetup {ready with pc := 0} rfl
  have hArgumentN : arguments.indices 64 = 2*d+0 := by
    simp [arguments,quotientSetup,run,applyAssignment,value,destination,ready,entryReady,hN,hn]
  have argumentIndex (i : ℕ) (hi : i ≠ 64) : arguments.indices i = ready.indices i := by
    apply run_index_outside
    simp [quotientSetup,destination,hi]
  obtain ⟨quotiented,heQuo,hhQuo,hpQuo,hD,hRem,hmQuo,hrQuo,hiQuo⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_correct 2 d 0 (by decide) (by decide)
      {arguments with pc := 0} rfl hArgumentN
  have quotientIndex (i : ℕ) (h64 : i ≠ 64) (h66 : i ≠ 66) (h67 : i ≠ 67)
      (h68 : i ≠ 68) (h69 : i ≠ 69) : quotiented.indices i = ready.indices i :=
    (hiQuo i h66 h67 h68 h69).trans (argumentIndex i h64)
  have hQN : quotiented.indices 1100 = n :=
    (quotientIndex 1100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readyIndex 1100 (by decide) (by decide) (by decide) (by decide)).trans hN)
  have hQB : quotiented.indices 1200 = base :=
    (quotientIndex 1200 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readyIndex 1200 (by decide) (by decide) (by decide) (by decide)).trans hBase)
  have hQS : quotiented.indices 1201 = stack :=
    (quotientIndex 1201 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readyIndex 1201 (by decide) (by decide) (by decide) (by decide)).trans hStack)
  have hQDepth : quotiented.indices 1202 = depth :=
    (quotientIndex 1202 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readyIndex 1202 (by decide) (by decide) (by decide) (by decide)).trans hDepth)
  have hQZero : quotiented.indices 1110 = 0 := by
    rw [quotientIndex 1110 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [ready,entryReady]
  have hQOne : quotiented.indices 1111 = 1 := by
    rw [quotientIndex 1111 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [ready,entryReady]
  have hQTwo : quotiented.indices 1112 = 2 := by
    rw [quotientIndex 1112 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [ready,entryReady]
  let result := run internalSetup {quotiented with pc := 0}
  obtain ⟨heInternal,hhInternal,hpInternal⟩ := program_correct internalSetup {quotiented with pc := 0} rfl
  have hControls : Controls n d 0 base stack depth result := by
    constructor <;> simp [result,internalSetup,run,applyAssignment,value,destination,hD,hQN,hQB,hQS,
      hQDepth,hQZero,hQOne,hQTwo]
  have hTail := ChainExecution.cons (program internalSetup) [] quotiented result result 3 0
    heInternal hhInternal (ChainExecution.nil result)
  have hMiddle := ChainExecution.cons (NLAFixedNaturalQuotient.quotientProgram 2) _ arguments quotiented result
    (3*d+5) _ heQuo hhQuo hTail
  have hAll := ChainExecution.cons (program quotientSetup) _ ready arguments result 1 _ heArgs hhArgs hMiddle
  have hTrace : ChainExecution (sources scheme 1) ready (3*d+12) result := by
    have hClock : 1+1+(3*d+5+1+(3+1+0)) = 3*d+12 := by omega
    simpa only [sources,hClock] using hAll
  have hBody := execute_sources scheme 1 (3*d+12) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources]) ready result hEntryPc hTrace
  let final : MachineState := {result with pc := address scheme 2}
  have hExecute : execute (inverseProgram scheme) (3*d+17) s = some final := by
    rw [show 3*d+17 = 5+(3*d+12) by omega,execute_add,hEntry,Option.bind_some]
    exact hBody
  refine ⟨final,hExecute,rfl,hControls.with_pc _,?_,?_,?_⟩
  · change (run internalSetup {quotiented with pc := 0}).memory = s.memory
    rw [run_memory,hmQuo]
    change (run quotientSetup {ready with pc := 0}).memory = s.memory
    rw [run_memory]
    rfl
  · change (run internalSetup {quotiented with pc := 0}).registers = s.registers
    rw [run_reals,hrQuo]
    change (run quotientSetup {ready with pc := 0}).registers = s.registers
    rw [run_reals]
    rfl
  · intro i hi
    have hInternal : result.indices i = quotiented.indices i := by
      apply run_index_outside
      simp [internalSetup,destination]
      omega
    exact hInternal.trans ((quotientIndex i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (readyIndex i (by omega) (by omega) (by omega) (by omega)))

theorem gather_separate (base n d row column target : ℕ) (hd : 1 ≤ d) (hn : n = 2*d)
    (hRow : row < 2) (hColumn : column < 2) (hTarget : 4 ≤ target) :
    base+2*(row*d*n+column*d)+2*n*d ≤ slot base n target := by
  have hR := Nat.mul_le_mul_right n (Nat.mul_le_mul_right d (show row ≤ 1 by omega))
  have hC := Nat.mul_le_mul_right d (show column ≤ 1 by omega)
  have hT := Nat.mul_le_mul_right (n*n) hTarget
  have hSquare : n*n = 4*(d*d) := by rw [hn];ring
  have hPair : d*n = 2*(d*d) := by rw [hn];ring
  have hD : d ≤ d*d := by nlinarith only [hd]
  unfold slot
  nlinarith only [hR,hC,hT,hSquare,hPair,hD]

theorem gather_source_trace (n d stage base stack depth row column target : ℕ)
    (hd : 1 ≤ d) (hn : n = 2*d) (hRow : row < 2) (hColumn : column < 2) (hTarget : 4 ≤ target)
    (s : MachineState) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, ChainExecution (gatherSources row column target) s ticks final ∧
      ticks ≤ 60*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n target) d = readBlock s.memory base n d row column ∧
      (∀ a, a < slot base n target ∨ slot base n target+2*d*d ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let dimensioned := run (dimensionAssignments true) {s with pc := 0}
  obtain ⟨heDim,hhDim,hpDim⟩ := program_correct (dimensionAssignments true) {s with pc := 0} rfl
  obtain ⟨hDim0,hDim20,hDim66⟩ := dimensions_values true n d {s with pc := 0} h.dimension h.child h.zero
  change dimensioned.indices 0 = d at hDim0
  change dimensioned.indices 20 = n at hDim20
  change dimensioned.indices 66 = d at hDim66
  have dimensionIndex (i : ℕ) (hi : 74 ≤ i) : dimensioned.indices i = s.indices i := by
    apply run_index_outside
    simp [dimensionAssignments,destination]
    omega
  let addressed := blockAddressOutcome {dimensioned with pc := 0} 16 1200 1100 0 row column
  have heAddress := blockAddress_execute 16 1200 1100 0 row column {dimensioned with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hhAddress : Halted (blockAddressProgram 16 1200 1100 0 row column) addressed := by
    simp [Halted,addressed,blockAddressOutcome,blockAddressProgram]
  have hAddressValue : addressed.indices 16 = base+2*(row*d*n+column*d) := by
    simp [addressed,blockAddressOutcome,dimensionIndex 1200 (by decide),dimensionIndex 1100 (by decide),
      h.base,h.dimension,hDim66]
  have addressIndex (i : ℕ) (hi : 74 ≤ i) : addressed.indices i = s.indices i := by
    simp [addressed,blockAddressOutcome,show i ≠ 71 by omega,show i ≠ 72 by omega,
      show i ≠ 73 by omega,show i ≠ 16 by omega,dimensionIndex i hi]
  let arguments := run (slotAssignments 17 target) {addressed with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct (slotAssignments 17 target) {addressed with pc := 0} rfl
  have hDestination : arguments.indices 17 = slot base n target := by
    have hv := slot_value 17 target {addressed with pc := 0}
    change arguments.indices 17 = _ at hv
    rw [hv,addressIndex 1200 (by decide),addressIndex 1070 (by decide),h.base,h.square]
    unfold slot
    ring
  have argumentIndex (i : ℕ) (hi : 74 ≤ i) (hScratch : i ≠ 1072) :
      arguments.indices i = s.indices i :=
    (slot_frame 17 target {addressed with pc := 0} i (by omega) hScratch).trans (addressIndex i hi)
  have hSource : arguments.indices 16 = base+2*(row*d*n+column*d) :=
    (slot_frame 17 target {addressed with pc := 0} 16 (by decide) (by decide)).trans hAddressValue
  have hM : arguments.indices 0 = d := by
    rw [slot_frame 17 target {addressed with pc := 0} 0 (by decide) (by decide)]
    simpa [addressed,blockAddressOutcome] using hDim0
  have hStride : arguments.indices 20 = n := by
    rw [slot_frame 17 target {addressed with pc := 0} 20 (by decide) (by decide)]
    simpa [addressed,blockAddressOutcome] using hDim20
  have hMemory : arguments.memory = s.memory := by
    dsimp only [arguments]
    rw [run_memory]
    change dimensioned.memory = s.memory
    exact run_memory _ _
  have hRegisters : arguments.registers = s.registers := by
    dsimp only [arguments]
    rw [run_reals]
    change dimensioned.registers = s.registers
    exact run_reals _ _
  obtain ⟨t,final,he,hh,ht,hw,hm,hi,hr⟩ := gather_block_correct d n base row column (slot base n target)
    {arguments with pc := 0} (by omega) (Or.inr (gather_separate base n d row column target hd hn hRow hColumn hTarget))
      rfl hM hStride hSource hDestination
  have hTail := ChainExecution.cons NLAMatrixBlockGather.blockGatherProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hArgsTail := ChainExecution.cons (program (slotAssignments 17 target)) _ addressed arguments final 3 _ heArgs hhArgs hTail
  have hAddressTail := ChainExecution.cons (blockAddressProgram 16 1200 1100 0 row column) _ dimensioned addressed final 12 _ heAddress hhAddress hArgsTail
  have hTrace := ChainExecution.cons (program (dimensionAssignments true)) _ s dimensioned final 3 _ heDim hhDim hAddressTail
  have hClock : 3+1+(12+1+(3+1+(t+1+0))) = t+22 := by omega
  have hIndex (i : ℕ) (hI : 1063 ≤ i) (hScratch : i ≠ 1072) : final.indices i = s.indices i :=
    (hi i (by omega)).trans (argumentIndex i (by omega) hScratch)
  refine ⟨t+22,final,by simpa only [gatherSources,hClock] using hTrace,?_,h.transfer hIndex,?_,?_,hIndex,?_⟩
  · have hSquare := Nat.mul_self_le_mul_self (show d ≤ n by omega)
    nlinarith only [ht,hSquare]
  · simpa only [hMemory] using hw
  · intro a ha
    exact (hm a ha).trans (congrFun hMemory a)
  · intro i hI
    exact (hr i hI).trans (congrFun hRegisters i)

theorem slot_le (base n left right : ℕ) (h : left ≤ right) : slot base n left ≤ slot base n right := by
  unfold slot
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h)) base

theorem slot_gap (base n d left right : ℕ) (hD : d ≤ n) (hGap : left+2 ≤ right) :
    slot base n left+2*d*d ≤ slot base n right := by
  have hSquare := Nat.mul_self_le_mul_self hD
  have hOffset := Nat.mul_le_mul_right (n*n) hGap
  unfold slot
  nlinarith only [hSquare,hOffset]

theorem gather_blocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d stage base stack depth : ℕ) (hd : 1 ≤ d) (hn : n = 2*d)
    (s : MachineState) (hpc : s.pc = address scheme 2) (h : Controls n d stage base stack depth s) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = address scheme 3 ∧
      ticks ≤ 240*(n*n+1) ∧ Controls n d stage base stack depth final ∧
      readMatrix final.memory (slot base n 4) d = readBlock s.memory base n d 0 0 ∧
      readMatrix final.memory (slot base n 6) d = readBlock s.memory base n d 0 1 ∧
      readMatrix final.memory (slot base n 8) d = readBlock s.memory base n d 1 0 ∧
      readMatrix final.memory (slot base n 10) d = readBlock s.memory base n d 1 1 ∧
      (∀ a, a < slot base n 4 ∨ slot base n 12 ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1063 ≤ i → i ≠ 1072 → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  have hD : d ≤ n := by omega
  obtain ⟨t1,s1,he1,ht1,h1,hw1,hf1,hi1,hr1⟩ :=
    gather_source_trace n d stage base stack depth 0 0 4 hd hn (by decide) (by decide) (by decide) s h
  obtain ⟨t2,s2,he2,ht2,h2,hw2,hf2,hi2,hr2⟩ :=
    gather_source_trace n d stage base stack depth 0 1 6 hd hn (by decide) (by decide) (by decide) s1 h1
  obtain ⟨t3,s3,he3,ht3,h3,hw3,hf3,hi3,hr3⟩ :=
    gather_source_trace n d stage base stack depth 1 0 8 hd hn (by decide) (by decide) (by decide) s2 h2
  obtain ⟨t4,s4,he4,ht4,h4,hw4,hf4,hi4,hr4⟩ :=
    gather_source_trace n d stage base stack depth 1 1 10 hd hn (by decide) (by decide) (by decide) s3 h3
  have low1 (a : ℕ) (ha : a < slot base n 4) : s1.memory a = s.memory a := hf1 a (Or.inl ha)
  have low2 (a : ℕ) (ha : a < slot base n 4) : s2.memory a = s.memory a :=
    (hf2 a (Or.inl (ha.trans_le (slot_le base n 4 6 (by decide))))).trans (low1 a ha)
  have low3 (a : ℕ) (ha : a < slot base n 4) : s3.memory a = s.memory a :=
    (hf3 a (Or.inl (ha.trans_le (slot_le base n 4 8 (by decide))))).trans (low2 a ha)
  have hB : readMatrix s2.memory (slot base n 6) d = readBlock s.memory base n d 0 1 :=
    hw2.trans (NLAMatrixLinearForms.readBlock_before_frame s1.memory s.memory base n d 0 1
      (slot base n 4) hD (gather_separate base n d 0 1 4 hd hn (by decide) (by decide) (by decide)) low1)
  have hC : readMatrix s3.memory (slot base n 8) d = readBlock s.memory base n d 1 0 :=
    hw3.trans (NLAMatrixLinearForms.readBlock_before_frame s2.memory s.memory base n d 1 0
      (slot base n 4) hD (gather_separate base n d 1 0 4 hd hn (by decide) (by decide) (by decide)) low2)
  have hDValue : readMatrix s4.memory (slot base n 10) d = readBlock s.memory base n d 1 1 :=
    hw4.trans (NLAMatrixLinearForms.readBlock_before_frame s3.memory s.memory base n d 1 1
      (slot base n 4) hD (gather_separate base n d 1 1 4 hd hn (by decide) (by decide) (by decide)) low3)
  have preserve1 (left : ℕ) (hEnd : slot base n left+2*d*d ≤ slot base n 6) :
      readMatrix s2.memory (slot base n left) d = readMatrix s1.memory (slot base n left) d :=
    NLAMatrixPaddingMemory.readMatrix_low_frame s1.memory s2.memory (slot base n left) d (slot base n 6)
      hEnd (fun a ha => hf2 a (Or.inl ha))
  have preserve2 (left : ℕ) (hEnd : slot base n left+2*d*d ≤ slot base n 8) :
      readMatrix s3.memory (slot base n left) d = readMatrix s2.memory (slot base n left) d :=
    NLAMatrixPaddingMemory.readMatrix_low_frame s2.memory s3.memory (slot base n left) d (slot base n 8)
      hEnd (fun a ha => hf3 a (Or.inl ha))
  have preserve3 (left : ℕ) (hEnd : slot base n left+2*d*d ≤ slot base n 10) :
      readMatrix s4.memory (slot base n left) d = readMatrix s3.memory (slot base n left) d :=
    NLAMatrixPaddingMemory.readMatrix_low_frame s3.memory s4.memory (slot base n left) d (slot base n 10)
      hEnd (fun a ha => hf4 a (Or.inl ha))
  have hTrace := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append he1 he2) he3) he4
  have hAll : ChainExecution (sources scheme 2) s (t1+t2+t3+t4) s4 := by
    simpa only [sources,List.append_assoc] using hTrace
  have hExecution := execute_sources scheme 2 (t1+t2+t3+t4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources,gatherSources]) s s4 hpc hAll
  let final : MachineState := {s4 with pc := address scheme 3}
  refine ⟨t1+t2+t3+t4,final,hExecution,rfl,by omega,h4.with_pc _,?_,?_,?_,hDValue,?_,?_,?_⟩
  · exact (preserve3 4 (slot_gap base n d 4 10 hD (by decide))).trans
      ((preserve2 4 (slot_gap base n d 4 8 hD (by decide))).trans
        ((preserve1 4 (slot_gap base n d 4 6 hD (by decide))).trans hw1))
  · exact (preserve3 6 (slot_gap base n d 6 10 hD (by decide))).trans
      ((preserve2 6 (slot_gap base n d 6 8 hD (by decide))).trans hB)
  · exact (preserve3 8 (slot_gap base n d 8 10 hD (by decide))).trans hC
  · intro a ha
    have apart (target : ℕ) (hLow : 4 ≤ target) (hHigh : target+2 ≤ 12) :
        a < slot base n target ∨ slot base n target+2*d*d ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl (ha.trans_le (slot_le base n 4 target hLow))
      · exact Or.inr ((slot_gap base n d target 12 hD hHigh).trans ha)
    exact (hf4 a (apart 10 (by decide) (by decide))).trans
      ((hf3 a (apart 8 (by decide) (by decide))).trans
        ((hf2 a (apart 6 (by decide) (by decide))).trans (hf1 a (apart 4 (by decide) (by decide)))))
  · intro i hI hScratch
    exact (hi4 i hI hScratch).trans ((hi3 i hI hScratch).trans ((hi2 i hI hScratch).trans (hi1 i hI hScratch)))
  · intro i hI
    exact (hr4 i hI).trans ((hr3 i hI).trans ((hr2 i hI).trans (hr1 i hI)))

end NLAPositiveInverseOperations
