module

public import SpectralRegularisation.Implementation.PositiveInverseControlFlowWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseFirstDescent
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseCalls NLAMatrixMemoryRefinement

/-- Actual internal entry, four gathers, first child input copy and charged
stack push. The child sees the original leading block, not a supplied array. -/
theorem first_descent {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n d base stack depth : ℕ) (hd : 1 ≤ d) (hn : n = 2*d)
    (hSpace : arenaEnd q R base n ≤ stack) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1100 = n) (hBase : s.indices 1200 = base)
    (hStack : s.indices 1201 = stack) (hDepth : s.indices 1202 = depth) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = 0 ∧
      ticks ≤ 400*(n*n+1) ∧ final.indices 1100 = d ∧
      final.indices 1200 = childBase q R base n ∧ final.indices 1201 = stack+3 ∧ final.indices 1202 = depth+1 ∧
      readMatrix final.memory (childBase q R base n) d = readBlock s.memory base n d 0 0 ∧
      readMatrix final.memory (slot base n 6) d = readBlock s.memory base n d 0 1 ∧
      readMatrix final.memory (slot base n 8) d = readBlock s.memory base n d 1 0 ∧
      readMatrix final.memory (slot base n 10) d = readBlock s.memory base n d 1 1 ∧
      (∀ i < 3, final.memory (stack+i) = ([n,0,d].getD i 0 : ℝ)) ∧
      (∀ a, (a < slot base n 4 ∨ childBase q R base n+2*d*d ≤ a) →
        (a < stack ∨ stack+3 ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hD : d ≤ n := by omega
  obtain ⟨ready,hEntry,hReadyPc,hReady,hmEntry,hrEntry,hiEntry⟩ := internal_entry scheme n d base stack depth
    hd hn s hpc hN hBase hStack hDepth
  obtain ⟨tGather,gathered,hGather,hGatherPc,htGather,hGatherControls,hM,hB,hC,hDValue,hmGather,hiGather,hrGather⟩ :=
    gather_blocks scheme n d 0 base stack depth hd hn ready hReadyPc hReady
  rw [hmEntry] at hM hB hC hDValue
  obtain ⟨tCopy,copyResult,hCopy,htCopy,hCopyControls,hCopiedM,hmCopy,hiCopy,hrCopy⟩ :=
    child_input_trace q R n d 0 base stack depth 4 hD (by decide) gathered hGatherControls
  have heCopy := execute_sources scheme 3 tCopy (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [sources,copyChildInputSources]) gathered copyResult hGatherPc hCopy
  let copied : MachineState := {copyResult with pc := address scheme 4}
  have hCopiedControls : Controls n d 0 base stack depth copied := hCopyControls.with_pc _
  obtain ⟨final,hPush,hFinalPc,hFinalN,hFinalBase,hFinalCursor,hFinalDepth,hWords,hmPush,hiPush,hrPush⟩ :=
    push_descend scheme n d 0 base stack depth copied rfl hCopiedControls
  have hChildEnd : childBase q R base n+2*d*d ≤ stack := by
    have hCoeff := arenaCoefficient_ge q R
    have hSquare := Nat.mul_self_le_mul_self hD
    have hCoefMul := Nat.mul_le_mul_right (n*n) hCoeff
    unfold NLAPositiveInverseLayout.childBase NLAPositiveInverseLayout.arenaEnd at *
    nlinarith only [hSpace,hSquare,hCoefMul]
  have hChildValue : readMatrix final.memory (childBase q R base n) d = readBlock s.memory base n d 0 0 := by
    have hp := NLAMatrixPaddingMemory.readMatrix_low_frame copied.memory final.memory (childBase q R base n) d
      stack hChildEnd (by intro a ha;exact hmPush a (Or.inl ha))
    exact hp.trans (hCopiedM.trans hM)
  have parentSlot (offset : ℕ) (hOffset : offset ≤ 26) :
      readMatrix final.memory (slot base n offset) d = readMatrix gathered.memory (slot base n offset) d := by
    have hEnd : slot base n offset+2*d*d ≤ childBase q R base n :=
      (source_slot_before_product base n d offset hD hOffset).trans
        ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))
    have hp := NLAMatrixPaddingMemory.readMatrix_low_frame copied.memory final.memory (slot base n offset) d
      stack (hEnd.trans (by omega)) (by intro a ha;exact hmPush a (Or.inl ha))
    have hc := NLAMatrixPaddingMemory.readMatrix_low_frame gathered.memory copyResult.memory (slot base n offset) d
      (childBase q R base n) hEnd (by intro a ha;exact hmCopy a (Or.inl ha))
    exact hp.trans hc
  have hExecute : execute (inverseProgram scheme) ((3*d+17)+tGather+tCopy+25) s = some final := by
    rw [show (3*d+17)+tGather+tCopy+25 = (3*d+17)+(tGather+(tCopy+25)) by omega,
      execute_add,hEntry,Option.bind_some,execute_add,hGather,Option.bind_some,execute_add,heCopy,Option.bind_some]
    exact hPush
  refine ⟨(3*d+17)+tGather+tCopy+25,final,hExecute,hFinalPc,?_,hFinalN,hFinalBase,hFinalCursor,hFinalDepth,
    hChildValue,(parentSlot 6 (by decide)).trans hB,(parentSlot 8 (by decide)).trans hC,
    (parentSlot 10 (by decide)).trans hDValue,hWords,?_,?_,?_⟩
  · have hNSquare : n ≤ n*n+1 := by nlinarith
    nlinarith only [htGather,htCopy,hD,hNSquare]
  · intro a ha hStackApart
    have hCopyApart : a < childBase q R base n ∨ childBase q R base n+2*d*d ≤ a := by
      rcases ha with ha|ha
      · have hLow : slot base n 4 ≤ childBase q R base n := by
          have hb := source_slot_before_product base n d 4 hD (by decide)
          have he := product_output_before_child q R base n d hD
          omega
        exact Or.inl (ha.trans_le hLow)
      · exact Or.inr ha
    have hGatherApart : a < slot base n 4 ∨ slot base n 12 ≤ a := by
      rcases ha with ha|ha
      · exact Or.inl ha
      · have hb := source_slot_before_product base n d 12 hD (by decide)
        have he := product_output_before_child q R base n d hD
        exact Or.inr (by omega)
    exact (hmPush a hStackApart).trans ((hmCopy a hCopyApart).trans ((hmGather a hGatherApart).trans (congrFun hmEntry a)))
  · intro i hi
    exact (hiPush i hi).trans ((hiCopy i (by omega) (by omega)).trans
      ((hiGather i (by omega) (by omega)).trans (hiEntry i hi)))
  · intro i hi
    exact (hrPush i (by omega)).trans ((hrCopy i (by omega)).trans
      ((hrGather i (by omega)).trans (congrFun hrEntry i)))

end NLAPositiveInverseFirstDescent
