module

public import SpectralRegularisation.Implementation.MatrixOutputFormsWork

@[expose] public section

noncomputable section
namespace NLAUniformMatrixRecursiveExecution

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformMatrixSchedulerTerms NLAMatrixMemoryRefinement NLAMatrixLinearForms NLAMatrixOutputForms
open scoped BigOperators

/-! Recursive execution of the fixed controller. No root wrapper or
arbitrary-size runtime theorem is claimed by this developing module. -/

structure NodeInputs (R n base coefficients cursor : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 64 = n
  activeBase : s.indices 1001 = base
  stackCursor : s.indices 1000 = cursor
  rankLimit : s.indices 1008 = R
  one : s.indices 1009 = 1
  zero : s.indices 1011 = 0
  two : s.indices 1012 = 2
  four : s.indices 1013 = 4
  coefficientBase : s.indices 1023 = coefficients
  rootCursor : s.indices 1002 ≤ cursor

theorem NodeInputs.with_pc {R n base coefficients cursor : ℕ} {s : MachineState}
    (h : NodeInputs R n base coefficients cursor s) (pc : ℕ) :
    NodeInputs R n base coefficients cursor {s with pc := pc} :=
  ⟨h.dimension, h.activeBase, h.stackCursor, h.rankLimit, h.one, h.zero, h.two,
    h.four, h.coefficientBase, h.rootCursor⟩

structure NodeCertificate (q R n base cursor depth clock : ℕ) (s : MachineState) where
  ticks : ℕ
  final : MachineState
  execution : execute (coreProgram q R) ticks s = some final
  returnPC : final.pc = coreLabel q R 5
  clockBound : ticks ≤ clock
  product : readMatrix final.memory (base + 4*n*n) n =
    readMatrix s.memory base n * readMatrix s.memory (base + 2*n*n) n
  dimension : final.indices 64 = n
  highIndices : ∀ i, 74 ≤ i → final.indices i = s.indices i
  highRegisters : ∀ i, 9 ≤ i → final.registers i = s.registers i
  lowMemory : ∀ a, a < base + 4*n*n → final.memory a = s.memory a
  highMemory : ∀ a, arenaEnd base n ≤ a →
    (a < cursor ∨ cursor + 3*depth ≤ a) → final.memory a = s.memory a

def NodeCorrect {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (n depth clock : ℕ) : Prop :=
  ∀ (base coefficients cursor : ℕ) (s : MachineState),
    s.pc = coreLabel q R 0 → NodeInputs R n base coefficients cursor s →
    coefficients + 3*(R*q*q) ≤ base → CoefficientTable scheme s.memory coefficients →
    arenaEnd base n ≤ cursor → Nonempty (NodeCertificate q R n base cursor depth clock s)

theorem node_leaf_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    NodeCorrect scheme 1 0 21 := by
  intro base coefficients cursor s hpc hReady hTableBefore hTable hArena
  obtain ⟨final, hExecution, hPC, hProduct, hMemory, hIndices, hRegisters⟩ :=
    core_leaf_matrix_execute q R base s hpc hReady.one hReady.dimension hReady.activeBase
      hReady.zero hReady.two hReady.four
  refine ⟨⟨21, final, hExecution, hPC, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using hProduct
  · exact (hIndices 64 (by decide)).trans hReady.dimension
  · intro i hi; exact hIndices i (by omega)
  · intro i hi; exact hRegisters i (by omega)
  · intro a ha
    apply hMemory a <;> omega
  · intro a ha hStack
    apply hMemory a <;> unfold arenaEnd at ha <;> omega

theorem child_arena_inside (q n m base : ℕ) (hq : 2 ≤ q) (hOrder : n = q*m) :
    arenaEnd (childBase base n) m ≤ arenaEnd base n := by
  have hDouble : 2*m ≤ n := by
    have hMul := Nat.mul_le_mul_right m hq
    omega
  have hSquare := Nat.mul_self_le_mul_self hDouble
  unfold arenaEnd childBase
  nlinarith only [hSquare]

theorem parent_before_child (n m base : ℕ) :
    tempBase base n ≤ childBase base n + 4*m*m := by
  unfold tempBase childBase
  nlinarith only [Nat.zero_le (n*n), Nat.zero_le (m*m)]

theorem inputBlocks_congr_low {q : ℕ} (left right : ℕ → ℝ) (base n m : ℕ) (side : ℕ)
    (hOrder : n = q*m) (hSide : side ≤ 1) (hNm : m ≤ n)
    (hLow : ∀ a, a < tempBase base n → left a = right a) :
    inputBlocks (q := q) left base n m side = inputBlocks right base n m side := by
  funext row column
  apply readBlock_before_frame left right (parentInputBase base n side) n m row.val column.val
    (tempBase base n) hNm
  · exact parent_block_before_temp q n m base side row.val column.val hOrder hSide row.isLt column.isLt
  · exact hLow

def iterationBudget (q R n childClock : ℕ) : ℕ :=
  childClock + (11*R+300)*(n*n+1) + 300*q*q

structure RankStepCertificate (q R n m base coefficients cursor depth childClock : ℕ)
    (scheme : NLAFixedRankMatrix.Scheme q R) (rank : Fin R) (s : MachineState) where
  ticks : ℕ
  final : MachineState
  execution : execute (coreProgram q R) ticks s = some final
  nextPC : final.pc = coreLabel q R 3
  clockBound : ticks ≤ iterationBudget q R n childClock
  inputs : NodeInputs R n base coefficients cursor final
  nextRank : final.indices 65 = rank.val + 1
  childSize : final.indices 66 = m
  highIndices : ∀ i, 74 ≤ i → final.indices i = s.indices i
  highRegisters : ∀ i, 9 ≤ i → final.registers i = s.registers i
  blockUpdate : ∀ i j : Fin q,
    readBlock final.memory (base+4*n*n) n m i.val j.val =
      readBlock s.memory (base+4*n*n) n m i.val j.val +
        scheme.c rank i j •
          (NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) *
            NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1))
  lowMemory : ∀ a, a < base+4*n*n → final.memory a = s.memory a
  highMemory : ∀ a, arenaEnd base n ≤ a →
    (a < cursor ∨ cursor + 3*(depth+1) ≤ a) → final.memory a = s.memory a


theorem readOutputBlock_low_frame {q n m : ℕ} (before after : ℕ → ℝ) (base : ℕ)
    (hOrder : n = q*m) (row column : Fin q)
    (hLow : ∀ a, a < tempBase base n → after a = before a) :
    readBlock after (base+4*n*n) n m row.val column.val =
      readBlock before (base+4*n*n) n m row.val column.val := by
  ext u v
  have hEnd := output_row_before_temp base hOrder row column u.val u.isLt
  let origin := outputBlockAddress base n m row.val column.val
  have hEven : after (origin+2*(n*u.val+v.val)) = before (origin+2*(n*u.val+v.val)) :=
    hLow _ (by dsimp [origin] at *; nlinarith only [hEnd, v.isLt])
  have hOdd : after (origin+2*(n*u.val+v.val)+1) = before (origin+2*(n*u.val+v.val)+1) :=
    hLow _ (by dsimp [origin] at *; nlinarith only [hEnd, v.isLt])
  change Complex.mk (after (origin+2*(n*u.val+v.val))) (after (origin+2*(n*u.val+v.val)+1)) =
    Complex.mk (before (origin+2*(n*u.val+v.val))) (before (origin+2*(n*u.val+v.val)+1))
  rw [hEven, hOdd]

theorem execution_trans {p : Program} {a b c : MachineState} {u v : ℕ}
    (hab : execute p u a = some b) (hbc : execute p v b = some c) :
    execute p (u+v) a = some c := by
  rw [execute_add, hab, Option.bind_some]
  exact hbc

/-- One complete actual recursive rank step. The child procedure premise is
the induction hypothesis for the next smaller radix order; all preparation,
stack storage/decoding, caller control and reconstruction are executed here. -/
theorem rank_step_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients cursor depth childClock : ℕ) (rank : Fin R) (hq : 2 ≤ q)
    (hOrder : n = q*m) (hNm : m ≤ n) (hChildCorrect : NodeCorrect scheme m depth childClock)
    (s : MachineState) (hpc : s.pc = coreLabel q R 4)
    (hReady : NodeInputs R n base coefficients cursor s) (hRank : s.indices 65 = rank.val)
    (hM : s.indices 66 = m) (hTableBefore : coefficients+3*(R*q*q) ≤ base)
    (hTable : CoefficientTable scheme s.memory coefficients) (hArena : arenaEnd base n ≤ cursor) :
    Nonempty (RankStepCertificate q R n m base coefficients cursor depth childClock scheme rank s) := by
  obtain ⟨prepTicks, entered, hPrep, hPrepPC, hPrepTicks, hEnterN, hEnterRank, hEnterM,
      hEnterBase, hEnterCursor, hSavedN, hSavedRank, hSavedM, hChildA, hChildB,
      hEnteredTable, hPrepLow, hPrepHigh, hPrepIndices, hPrepRegisters⟩ :=
    core_prepare_call_execute scheme n m base coefficients cursor rank s hpc hNm hOrder
      hReady.dimension hRank hM hReady.activeBase hReady.zero hReady.coefficientBase
      hReady.stackCursor hArena hTable hTableBefore
  have hEnteredInputs : NodeInputs R m (childBase base n) coefficients (cursor+3) entered := by
    refine ⟨hEnterN, hEnterBase, hEnterCursor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hPrepIndices 1008 (by decide) (by decide) (by decide)).trans hReady.rankLimit
    · exact (hPrepIndices 1009 (by decide) (by decide) (by decide)).trans hReady.one
    · exact (hPrepIndices 1011 (by decide) (by decide) (by decide)).trans hReady.zero
    · exact (hPrepIndices 1012 (by decide) (by decide) (by decide)).trans hReady.two
    · exact (hPrepIndices 1013 (by decide) (by decide) (by decide)).trans hReady.four
    · exact (hPrepIndices 1023 (by decide) (by decide) (by decide)).trans hReady.coefficientBase
    · rw [hPrepIndices 1002 (by decide) (by decide) (by decide)]
      exact hReady.rootCursor.trans (by omega)
  have hChildArena := child_arena_inside q n m base hq hOrder
  have hTableChildBefore : coefficients+3*(R*q*q) ≤ childBase base n := by
    have hBaseChild : base ≤ childBase base n := by unfold childBase; omega
    exact hTableBefore.trans hBaseChild
  obtain ⟨child⟩ := hChildCorrect (childBase base n) coefficients (cursor+3) entered
    hPrepPC hEnteredInputs hTableChildBefore hEnteredTable (hChildArena.trans (hArena.trans (by omega)))
  have hSaved (j : ℕ) (hj : j < 3) : child.final.memory (cursor+j) = entered.memory (cursor+j) := by
    apply child.highMemory
    · exact hChildArena.trans (hArena.trans (by omega))
    · exact Or.inl (by omega)
  have hRoot : child.final.indices 1002 = s.indices 1002 :=
    (child.highIndices 1002 (by decide)).trans (hPrepIndices 1002 (by decide) (by decide) (by decide))
  have hReturnedCursor : child.final.indices 1000 = cursor+3 :=
    (child.highIndices 1000 (by decide)).trans hEnterCursor
  have hReturnedBase : child.final.indices 1001 = childBase base n :=
    (child.highIndices 1001 (by decide)).trans hEnterBase
  have hReturnedZero : child.final.indices 1011 = 0 :=
    (child.highIndices 1011 (by decide)).trans hEnteredInputs.zero
  let headed : MachineState := {child.final with pc := coreLabel q R 6}
  have hReturnPositive : s.indices 1002 < cursor+3 :=
    lt_of_le_of_lt hReady.rootCursor (by omega)
  have hGuard : execute (coreProgram q R) 1 child.final = some headed := by
    have h := core_return_guard_execute q R (s.indices 1002) (cursor+3) child.final
      child.returnPC hRoot hReturnedCursor
    simpa only [if_pos hReturnPositive] using h
  have hSavedN' : headed.memory cursor = (n : ℝ) := by
    have h := hSaved 0 (by decide)
    simp only [Nat.add_zero] at h
    exact h.trans hSavedN
  obtain ⟨popTicks, popped, hPop, hPopPC, hPopTicks, hPopN, hPopRank, hPopM,
      hPopBase, hPopCursor, hPopSource, hPopMemory, hPopIndices, hPopRegisters⟩ :=
    core_pop_execute q R n rank.val m cursor base headed rfl child.dimension
      (by simpa [childBase] using hReturnedBase) hReturnedCursor hReturnedZero
      hSavedN'
      ((hSaved 1 (by decide)).trans hSavedRank) ((hSaved 2 (by decide)).trans hSavedM)
  have hPopProtected (i : ℕ) (hi : 74 ≤ i) (h1000 : i ≠ 1000) (h1001 : i ≠ 1001) :
      popped.indices i = s.indices i :=
    (hPopIndices i hi h1000 h1001).trans
      ((child.highIndices i hi).trans (hPrepIndices i hi h1000 h1001))
  have hReturnedLow : ∀ a, a < tempBase base n → popped.memory a = s.memory a := by
    intro a ha
    rw [hPopMemory]
    exact (child.lowMemory a (lt_of_lt_of_le ha (parent_before_child n m base))).trans (hPrepLow a ha)
  have hPoppedTable : CoefficientTable scheme popped.memory coefficients :=
    coefficient_table_preserved_low scheme base coefficients n popped.memory s.memory
      hReturnedLow hTableBefore hTable
  have hProduct : readMatrix popped.memory (childBase base n+4*m*m) m =
      NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) *
        NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1) := by
    rw [hPopMemory]
    change readMatrix child.final.memory (childBase base n+4*m*m) m = _
    rw [child.product, hChildA, hChildB]
  obtain ⟨resumeTicks, final, hResume, hResumePC, hResumeTicks, hFinalN, hFinalRank, hFinalM,
      hResumeIndices, hBlocks, hChildFrame, hResumeMemory, hResumeRegisters⟩ :=
    core_resume_execute scheme n m base coefficients rank hNm hOrder hTableBefore popped hPopPC
      hPopN hPopRank hPopM (by simpa [childBase] using hPopSource) hPopBase
      ((hPopProtected 1011 (by decide) (by decide) (by decide)).trans hReady.zero)
      ((hPopProtected 1023 (by decide) (by decide) (by decide)).trans hReady.coefficientBase)
      ((hPopProtected 1009 (by decide) (by decide) (by decide)).trans hReady.one) hPoppedTable
  have hFinalIndices (i : ℕ) (hi : 74 ≤ i) : final.indices i = s.indices i := by
    rw [hResumeIndices i hi]
    by_cases h1000 : i = 1000
    · subst i; exact hPopCursor.trans hReady.stackCursor.symm
    by_cases h1001 : i = 1001
    · subst i; exact hPopBase.trans hReady.activeBase.symm
    exact hPopProtected i hi h1000 h1001
  have hPopClock := pop_clock_quadratic n rank.val m R popTicks (Nat.le_of_lt rank.isLt) hNm hPopTicks
  have hSquare := Nat.mul_self_le_mul_self hNm
  have hClock : prepTicks+child.ticks+1+popTicks+resumeTicks ≤ iterationBudget q R n childClock := by
    unfold iterationBudget
    nlinarith only [hPrepTicks, child.clockBound, hPopClock, hResumeTicks, hSquare]
  have hFinalReady : NodeInputs R n base coefficients cursor final := by
    refine ⟨hFinalN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hFinalIndices 1001 (by decide)).trans hReady.activeBase
    · exact (hFinalIndices 1000 (by decide)).trans hReady.stackCursor
    · exact (hFinalIndices 1008 (by decide)).trans hReady.rankLimit
    · exact (hFinalIndices 1009 (by decide)).trans hReady.one
    · exact (hFinalIndices 1011 (by decide)).trans hReady.zero
    · exact (hFinalIndices 1012 (by decide)).trans hReady.two
    · exact (hFinalIndices 1013 (by decide)).trans hReady.four
    · exact (hFinalIndices 1023 (by decide)).trans hReady.coefficientBase
    · rw [hFinalIndices 1002 (by decide)]
      exact hReady.rootCursor
  refine ⟨⟨prepTicks+child.ticks+1+popTicks+resumeTicks, final,
    execution_trans (execution_trans (execution_trans (execution_trans hPrep child.execution) hGuard) hPop) hResume,
    hResumePC, hClock, hFinalReady, hFinalRank, hFinalM, hFinalIndices, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact (hResumeRegisters i hi).trans
      ((hPopRegisters i (by omega)).trans ((child.highRegisters i hi).trans (hPrepRegisters i hi)))
  · intro i j
    rw [hBlocks i j, hProduct, readOutputBlock_low_frame s.memory popped.memory base hOrder i j hReturnedLow]
  · intro a ha
    exact (hResumeMemory a (Or.inl ha)).trans (hReturnedLow a (by
      change a < base+6*n*n
      nlinarith only [ha, Nat.zero_le (n*n)]))
  · intro a ha hStack
    have hTemp : tempBase base n ≤ a := by
      change base+16*n*n ≤ a at ha
      change base+6*n*n ≤ a
      nlinarith only [ha, Nat.zero_le (n*n)]
    have hOutsidePush : a < cursor ∨ cursor+3 ≤ a := by
      rcases hStack with h | h
      · exact Or.inl h
      · right; omega
    have hOutsideChild : a < cursor+3 ∨ cursor+3+3*depth ≤ a := by
      rcases hStack with h | h
      · exact Or.inl (by omega)
      · right; omega
    apply (hResumeMemory a (Or.inr hTemp)).trans
    rw [hPopMemory]
    exact (child.highMemory a (hChildArena.trans ha) hOutsideChild).trans (hPrepHigh a ha hOutsidePush)


theorem inputBlocks_congr_input {q : ℕ} (left right : ℕ → ℝ) (base n m side : ℕ)
    (hOrder : n = q*m) (hSide : side ≤ 1)
    (hLow : ∀ a, a < base+4*n*n → left a = right a) :
    inputBlocks (q := q) left base n m side = inputBlocks right base n m side := by
  have hMatrix : readMatrix left (parentInputBase base n side) n =
      readMatrix right (parentInputBase base n side) n := by
    apply readMatrix_congr
    intro j hj
    have hSideMul := Nat.mul_le_mul_right (2*n*n) hSide
    apply hLow
    unfold parentInputBase
    nlinarith only [hj, hSideMul]
  ext row column u v
  change readBlock left (parentInputBase base n side) n m row.val column.val u v =
    readBlock right (parentInputBase base n side) n m row.val column.val u v
  subst n
  rw [readBlock_parent, readBlock_parent, hMatrix]

def rankProduct {q R m : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (rank : Fin R)
    (A B : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) :
    Matrix (Fin m) (Fin m) ℂ :=
  NLAFixedRankMatrix.leftLinear scheme rank A * NLAFixedRankMatrix.rightLinear scheme rank B

def remainingProducts {q R m : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (A B : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) (start : ℕ) (i j : Fin q) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ r : Fin R, if start ≤ r.val then scheme.c r i j • rankProduct scheme r A B else 0

theorem remainingProducts_end {q R m : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (A B : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) (i j : Fin q) :
    remainingProducts scheme A B R i j = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  exact if_neg (by omega)

theorem remainingProducts_step {q R m : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (A B : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) (rank : Fin R) (i j : Fin q) :
    remainingProducts scheme A B rank.val i j =
      scheme.c rank i j • rankProduct scheme rank A B +
        remainingProducts scheme A B (rank.val+1) i j := by
  have hSplit (r : Fin R) :
      (if rank.val ≤ r.val then scheme.c r i j • rankProduct scheme r A B else 0) =
        (if r = rank then scheme.c rank i j • rankProduct scheme rank A B else 0) +
          (if rank.val+1 ≤ r.val then scheme.c r i j • rankProduct scheme r A B else 0) := by
    by_cases hSame : r = rank
    · subst r
      simp
    · have hNe : r.val ≠ rank.val := fun h => hSame (Fin.ext h)
      by_cases hLess : rank.val < r.val
      · simp [hSame, Nat.le_of_lt hLess, hLess]
      · have hNot : ¬ rank.val ≤ r.val := by omega
        have hNotNext : ¬ rank.val+1 ≤ r.val := by omega
        simp [hSame, hNot, hNotNext]
  unfold remainingProducts
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib]
  simp

theorem remainingProducts_zero {q R m : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (A B : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) (i j : Fin q) :
    remainingProducts scheme A B 0 i j = NLAFixedRankMatrix.schemeProduct scheme A B i j := by
  simp [remainingProducts, NLAFixedRankMatrix.schemeProduct, rankProduct]

structure RankLoopCertificate (q R n m base coefficients cursor depth childClock start : ℕ)
    (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) where
  ticks : ℕ
  final : MachineState
  execution : execute (coreProgram q R) ticks s = some final
  returnPC : final.pc = coreLabel q R 5
  clockBound : ticks ≤ (R-start)*(iterationBudget q R n childClock+1)+1
  inputs : NodeInputs R n base coefficients cursor final
  highIndices : ∀ i, 74 ≤ i → final.indices i = s.indices i
  highRegisters : ∀ i, 9 ≤ i → final.registers i = s.registers i
  blocks : ∀ i j : Fin q,
    readBlock final.memory (base+4*n*n) n m i.val j.val =
      readBlock s.memory (base+4*n*n) n m i.val j.val +
        remainingProducts scheme (inputBlocks s.memory base n m 0) (inputBlocks s.memory base n m 1) start i j
  lowMemory : ∀ a, a < base+4*n*n → final.memory a = s.memory a
  highMemory : ∀ a, arenaEnd base n ≤ a →
    (a < cursor ∨ cursor + 3*(depth+1) ≤ a) → final.memory a = s.memory a


/-- All R actual shared-callsite iterations. The decreasing measure counts
remaining ranks; it is a proof argument, not an additional machine instruction. -/
theorem rank_loop_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients cursor depth childClock start : ℕ)
    (hq : 2 ≤ q) (hOrder : n = q*m) (hNm : m ≤ n)
    (hChildCorrect : NodeCorrect scheme m depth childClock) (hStart : start ≤ R)
    (s : MachineState) (hpc : s.pc = coreLabel q R 3)
    (hReady : NodeInputs R n base coefficients cursor s) (hRank : s.indices 65 = start)
    (hM : s.indices 66 = m) (hTableBefore : coefficients+3*(R*q*q) ≤ base)
    (hTable : CoefficientTable scheme s.memory coefficients) (hArena : arenaEnd base n ≤ cursor) :
    Nonempty (RankLoopCertificate q R n m base coefficients cursor depth childClock start scheme s) := by
  by_cases hDone : start = R
  · rw [hDone] at hRank ⊢
    let final : MachineState := {s with pc := coreLabel q R 5}
    have hGuard : execute (coreProgram q R) 1 s = some final := by
      have h := core_rank_guard_execute q R R s hpc hRank hReady.rankLimit
      simpa only [lt_self_iff_false, ite_false] using h
    refine ⟨⟨1, final, hGuard, rfl, by simp, hReady.with_pc _, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi; rfl
    · intro i hi; rfl
    · intro i j
      simp only [remainingProducts_end, add_zero]
      rfl
    · intro a ha; rfl
    · intro a ha hs; rfl
  · have hLess : start < R := by omega
    let rank : Fin R := ⟨start, hLess⟩
    let guarded : MachineState := {s with pc := coreLabel q R 4}
    have hGuard : execute (coreProgram q R) 1 s = some guarded := by
      have h := core_rank_guard_execute q R start s hpc hRank hReady.rankLimit
      simpa only [if_pos hLess] using h
    obtain ⟨stepResult⟩ := rank_step_correct scheme n m base coefficients cursor depth childClock rank
      hq hOrder hNm hChildCorrect guarded rfl (hReady.with_pc _) hRank hM hTableBefore hTable hArena
    have hNextTable : CoefficientTable scheme stepResult.final.memory coefficients := by
      apply coefficient_table_preserved_low scheme base coefficients 0 stepResult.final.memory s.memory
        (fun a ha => stepResult.lowMemory a (by
          simp only [tempBase, Nat.mul_zero, Nat.add_zero] at ha
          omega)) hTableBefore hTable
    obtain ⟨tail⟩ := rank_loop_correct scheme n m base coefficients cursor depth childClock (start+1)
      hq hOrder hNm hChildCorrect (by omega) stepResult.final stepResult.nextPC stepResult.inputs
      stepResult.nextRank stepResult.childSize hTableBefore hNextTable hArena
    have hInputsA : inputBlocks (q := q) stepResult.final.memory base n m 0 = inputBlocks s.memory base n m 0 :=
      inputBlocks_congr_input stepResult.final.memory s.memory base n m 0 hOrder (by decide) stepResult.lowMemory
    have hInputsB : inputBlocks (q := q) stepResult.final.memory base n m 1 = inputBlocks s.memory base n m 1 :=
      inputBlocks_congr_input stepResult.final.memory s.memory base n m 1 hOrder (by decide) stepResult.lowMemory
    have hClock : 1+stepResult.ticks+tail.ticks ≤ (R-start)*(iterationBudget q R n childClock+1)+1 := by
      have hFuel : R-start = (R-(start+1))+1 := by omega
      rw [hFuel, Nat.add_mul, Nat.one_mul]
      have hOne := stepResult.clockBound
      have hTail := tail.clockBound
      omega
    refine ⟨⟨1+stepResult.ticks+tail.ticks, tail.final,
      execution_trans (execution_trans hGuard stepResult.execution) tail.execution,
      tail.returnPC, hClock, tail.inputs, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      exact (tail.highIndices i hi).trans (stepResult.highIndices i hi)
    · intro i hi
      exact (tail.highRegisters i hi).trans (stepResult.highRegisters i hi)
    · intro i j
      rw [tail.blocks i j, stepResult.blockUpdate i j, hInputsA, hInputsB]
      change (_ + scheme.c rank i j • rankProduct scheme rank _ _) + _ = _
      rw [remainingProducts_step scheme _ _ rank i j]
      exact add_assoc _ _ _
    · intro a ha
      exact (tail.lowMemory a ha).trans (stepResult.lowMemory a ha)
    · intro a ha hs
      exact (tail.highMemory a ha hs).trans (stepResult.highMemory a ha hs)
termination_by R-start
decreasing_by omega


theorem readBlock_of_zero_matrix {q n m : ℕ} (memory : ℕ → ℝ) (base : ℕ)
    (hOrder : n = q*m) (hZero : readMatrix memory base n = 0) (i j : Fin q) :
    readBlock memory base n m i.val j.val = 0 := by
  subst n
  ext u v
  rw [readBlock_parent, hZero]
  rfl

/-- Equality of ordinary-word blocks is equality of the full matrix product;
the radix enumeration is the explicit row-major Fin product equivalence. -/
theorem readMatrix_eq_product_of_blocks {q n m : ℕ} (before after : ℕ → ℝ) (base : ℕ)
    (hOrder : n = q*m)
    (hBlocks : ∀ i j : Fin q,
      readBlock after (base+4*n*n) n m i.val j.val =
        ((inputBlocks (q := q) before base n m 0 *
          inputBlocks (q := q) before base n m 1) : Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ)) i j) :
    readMatrix after (base+4*n*n) n =
      readMatrix before base n * readMatrix before (base+2*n*n) n := by
  subst n
  ext x y
  obtain ⟨⟨i,u⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j,v⟩, rfl⟩ := finProdFinEquiv.surjective y
  have h := congrArg (fun M => M u v) (hBlocks i j)
  simp only [Matrix.mul_apply, Matrix.sum_apply, inputBlocks, parentInputBase,
    Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_one, readBlock_parent] at h
  change _ = ∑ t : Fin (q*m), _
  rw [h]
  have hSum := (finProdFinEquiv : Fin q × Fin m ≃ Fin (q*m)).sum_comp
    (fun t => readMatrix before base (q*m) (finProdFinEquiv (i,u)) t *
      readMatrix before (base+2*(q*m)*(q*m)) (q*m) t (finProdFinEquiv (j,v)))
  simpa only [Fintype.sum_prod_type] using hSum

def nodeClock (q R : ℕ) : ℕ → ℕ
  | 0 => 21
  | depth+1 =>
      R*(iterationBudget q R (q^(depth+1)) (nodeClock q R depth)+1) +
        8*(q^(depth+1))*(q^(depth+1)) + 3*(q^depth) + 32

/-- Complete recursive matrix computation at every radix power by one fixed
controller. The table/arena/stack contracts are ordinary-memory layout inputs;
all recursive execution and field-product values are conclusions. -/
theorem node_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) :
    ∀ depth, NodeCorrect scheme (q^depth) depth (nodeClock q R depth) := by
  intro depth
  induction depth with
  | zero => simpa [nodeClock] using node_leaf_correct scheme
  | succ depth ih =>
    let n := q^(depth+1)
    let m := q^depth
    have hOrder : n = q*m := by dsimp [n,m]; rw [pow_succ]; ring
    have hMPos : 0 < m := pow_pos (by omega : 0 < q) _
    have hNm : m ≤ n := by
      have hMul := Nat.mul_le_mul_right m hq
      omega
    have hNInternal : 1 < n := by
      have hMul := Nat.mul_le_mul_right m hq
      nlinarith only [hMul, hOrder, hMPos]
    have hDivision : n/q = m := by
      rw [hOrder]
      simp [Nat.mul_comm, Nat.ne_of_gt (by omega : 0 < q)]
    intro base coefficients cursor s hpc hReady hTableBefore hTable hArena
    let entered : MachineState := {s with pc := coreLabel q R 2}
    have hEntry : execute (coreProgram q R) 1 s = some entered := by
      have h := core_entry_execute q R n s hpc hReady.one hReady.dimension
      simpa only [if_pos hNInternal] using h
    obtain ⟨initTicks, initialized, hInit, hInitPC, hInitTicks, hInitN, hInitRank, hInitM,
        hInitZero, hInitMemory, hInitIndices, hInitRegisters⟩ :=
      core_recursive_init_matrix_execute q R n base (by omega) entered rfl hReady.dimension hReady.activeBase
    have hInitChild : initialized.indices 66 = m := hInitM.trans hDivision
    have hInitReady : NodeInputs R n base coefficients cursor initialized := by
      refine ⟨hInitN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hInitIndices 1001 (by decide)).trans hReady.activeBase
      · exact (hInitIndices 1000 (by decide)).trans hReady.stackCursor
      · exact (hInitIndices 1008 (by decide)).trans hReady.rankLimit
      · exact (hInitIndices 1009 (by decide)).trans hReady.one
      · exact (hInitIndices 1011 (by decide)).trans hReady.zero
      · exact (hInitIndices 1012 (by decide)).trans hReady.two
      · exact (hInitIndices 1013 (by decide)).trans hReady.four
      · exact (hInitIndices 1023 (by decide)).trans hReady.coefficientBase
      · rw [hInitIndices 1002 (by decide)]
        exact hReady.rootCursor
    have hInitLow : ∀ a, a < base+4*n*n → initialized.memory a = s.memory a :=
      fun a ha => hInitMemory a (Or.inl ha)
    have hInitTable : CoefficientTable scheme initialized.memory coefficients :=
      coefficient_table_preserved_low scheme base coefficients 0 initialized.memory s.memory
        (fun a ha => hInitLow a (by
          simp only [tempBase, Nat.mul_zero, Nat.add_zero] at ha
          omega)) hTableBefore hTable
    obtain ⟨loop⟩ := rank_loop_correct scheme n m base coefficients cursor depth (nodeClock q R depth) 0
      hq hOrder hNm ih (by omega) initialized hInitPC hInitReady hInitRank hInitChild
      hTableBefore hInitTable hArena
    have hInputsA := inputBlocks_congr_input (q := q) initialized.memory s.memory base n m 0 hOrder (by decide) hInitLow
    have hInputsB := inputBlocks_congr_input (q := q) initialized.memory s.memory base n m 1 hOrder (by decide) hInitLow
    have hProduct : readMatrix loop.final.memory (base+4*n*n) n =
        readMatrix s.memory base n * readMatrix s.memory (base+2*n*n) n := by
      apply readMatrix_eq_product_of_blocks (q := q) (m := m) s.memory loop.final.memory base hOrder
        (by
          intro i j
          have hBlock := loop.blocks i j
          have hZeroBlock : readBlock initialized.memory (base+4*n*n) n m i.val j.val = 0 := by
            exact readBlock_of_zero_matrix initialized.memory _ hOrder hInitZero i j
          rw [hZeroBlock, zero_add, hInputsA, hInputsB, remainingProducts_zero,
            NLAFixedRankMatrix.schemeProduct_correct] at hBlock
          exact hBlock)
    have hClock : 1+initTicks+loop.ticks ≤ nodeClock q R (depth+1) := by
      have hLoop := loop.clockBound
      rw [Nat.sub_zero] at hLoop
      have hInitBound : initTicks ≤ 8*n*n+3*m+30 := by simpa only [hDivision] using hInitTicks
      change 1+initTicks+loop.ticks ≤ R*(iterationBudget q R n (nodeClock q R depth)+1)+8*n*n+3*m+32
      omega
    refine ⟨⟨1+initTicks+loop.ticks, loop.final,
      execution_trans (execution_trans hEntry hInit) loop.execution, loop.returnPC, hClock,
      hProduct, loop.inputs.dimension, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi
      exact (loop.highIndices i hi).trans (hInitIndices i hi)
    · intro i hi
      exact (loop.highRegisters i hi).trans (hInitRegisters i (by omega))
    · intro a ha
      exact (loop.lowMemory a ha).trans (hInitLow a ha)
    · intro a ha hStack
      have hAfter : base+6*n*n ≤ a := by
        change base+16*n*n ≤ a at ha
        nlinarith only [ha, Nat.zero_le (n*n)]
      exact (loop.highMemory a ha hStack).trans (hInitMemory a (Or.inr hAfter))

end NLAUniformMatrixRecursiveExecution

