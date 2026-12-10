module

public import SpectralRegularisation.Implementation.PositiveInverseRecoverChildWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseSecondDescent
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformPositiveInverseProgram NLAPositiveInverseLayout NLAPositiveInverseOperations
open NLAPositiveInverseCalls NLAPositiveInverseSchurPhase NLAMatrixMemoryRefinement

theorem second_descent {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n d base stack depth : ℕ) (hd : 1 ≤ d) (hn : n = 2*d)
    (hSpace : arenaEnd q R base n ≤ stack) (s : MachineState)
    (hpc : s.pc = address scheme 9) (h : Controls n d 0 base stack depth s)
    (K B C D : CMatrix d)
    (hK : readMatrix s.memory (slot base n 12) d = K)
    (hB : readMatrix s.memory (slot base n 6) d = B)
    (hC : readMatrix s.memory (slot base n 8) d = C)
    (hDValue : readMatrix s.memory (slot base n 10) d = D) :
    ∃ ticks final, execute (inverseProgram scheme) ticks s = some final ∧ final.pc = 0 ∧
      ticks ≤ 3*NLAUniformMatrixRoot.rootClock q R d+350*(n*n+1) ∧ final.indices 1100 = d ∧
      final.indices 1200 = childBase q R base n ∧ final.indices 1201 = stack+3 ∧ final.indices 1202 = depth+1 ∧
      readMatrix final.memory (childBase q R base n) d = D-(C*K)*B ∧
      readMatrix final.memory (slot base n 12) d = K ∧
      readMatrix final.memory (slot base n 14) d = K*B ∧
      readMatrix final.memory (slot base n 16) d = C*K ∧
      (∀ i < 3, final.memory (stack+i) = ([n,1,d].getD i 0 : ℝ)) ∧
      (∀ a, (a < slot base n 14 ∨ childBase q R base n+2*d*d ≤ a) →
        (a < stack ∨ stack+3 ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 1250 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hD : d ≤ n := by omega
  obtain ⟨tSchur,schur,hSchur,htSchur,hSchurControls,hP,hQ,hS,hmSchur,hiSchur,hrSchur⟩ :=
    schur_phase_trace scheme hq n d 0 base stack depth (by omega) hd hD s h
  rw [hK,hB] at hP
  rw [hC,hK] at hQ
  rw [hDValue,hC,hK,hB] at hS
  have heSchur := execute_sources scheme 9 tSchur (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources,productAndStoreSources,productSources,copySlotsSources,weightedSources]) s schur hpc hSchur
  let schurPC : MachineState := {schur with pc := address scheme 10}
  obtain ⟨tCopy,copied,hCopy,htCopy,hCopied,hChildValue,hmCopy,hiCopy,hrCopy⟩ :=
    child_input_trace q R n d 0 base stack depth 18 hD (by decide) schurPC (hSchurControls.with_pc _)
  let selected := run [.literal 1101 1] {copied with pc := 0}
  obtain ⟨heStage,hhStage,hpStage⟩ := program_correct [.literal 1101 1] {copied with pc := 0} rfl
  have hStageTrace := ChainExecution.cons (program [.literal 1101 1]) [] copied selected selected 1 0 heStage hhStage (ChainExecution.nil selected)
  have hCopyStage : ChainExecution (sources scheme 10) schurPC (tCopy+2) selected := by
    simpa only [sources] using NLAMatrixLinearForms.chainExecution_append hCopy hStageTrace
  have heCopy := execute_sources scheme 10 (tCopy+2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources,copyChildInputSources]) schurPC selected rfl hCopyStage
  have hSelected : Controls n d 1 base stack depth selected := by
    constructor <;> simp [selected,run,applyAssignment,value,destination,hCopied.dimension,hCopied.child,
      hCopied.square,hCopied.base,hCopied.cursor,hCopied.depth,hCopied.zero,hCopied.one,hCopied.two]
  let selectedPC : MachineState := {selected with pc := address scheme 4}
  change execute (inverseProgram scheme) tSchur s = some schurPC at heSchur
  change execute (inverseProgram scheme) (tCopy+2) schurPC = some selectedPC at heCopy
  obtain ⟨final,hPush,hFinalPc,hFinalN,hFinalBase,hFinalCursor,hFinalDepth,hWords,hmPush,hiPush,hrPush⟩ :=
    push_descend scheme n d 1 base stack depth selectedPC rfl (hSelected.with_pc _)
  have hSelectedMemory : selected.memory = copied.memory := run_memory _ _
  have hSelectedReal : selected.registers = copied.registers := run_reals _ _
  have selectedIndex (i : ℕ) (hi : 1250 ≤ i) : selected.indices i = copied.indices i := by
    apply run_index_outside
    simp [destination]
    omega
  have hChildEnd : childBase q R base n+2*d*d ≤ stack := by
    have hCoeff := arenaCoefficient_ge q R
    have hSquare := Nat.mul_self_le_mul_self hD
    have hCoefMul := Nat.mul_le_mul_right (n*n) hCoeff
    unfold NLAPositiveInverseLayout.childBase NLAPositiveInverseLayout.arenaEnd at *
    nlinarith only [hSpace,hSquare,hCoefMul]
  have parentSlot (offset : ℕ) (hOffset : offset ≤ 26) :
      readMatrix final.memory (slot base n offset) d = readMatrix schur.memory (slot base n offset) d := by
    have hEnd : slot base n offset+2*d*d ≤ childBase q R base n :=
      (source_slot_before_product base n d offset hD hOffset).trans
        ((Nat.le_add_right _ _).trans (product_output_before_child q R base n d hD))
    have hp := NLAMatrixPaddingMemory.readMatrix_low_frame selectedPC.memory final.memory (slot base n offset) d
      stack (hEnd.trans (by omega)) (by intro a ha;exact hmPush a (Or.inl ha))
    rw [hSelectedMemory] at hp
    have hc := NLAMatrixPaddingMemory.readMatrix_low_frame schur.memory copied.memory (slot base n offset) d
      (childBase q R base n) hEnd (by intro a ha;exact hmCopy a (Or.inl ha))
    exact hp.trans hc
  have hKSchur : readMatrix schur.memory (slot base n 12) d = K := by
    have hp := NLAMatrixPaddingMemory.readMatrix_low_frame s.memory schur.memory (slot base n 12) d
      (slot base n 14) (slot_gap base n d 12 14 hD (by decide)) (by intro a ha;exact hmSchur a (Or.inl ha))
    exact hp.trans hK
  have hInput : readMatrix final.memory (childBase q R base n) d = D-(C*K)*B := by
    have hp := NLAMatrixPaddingMemory.readMatrix_low_frame selectedPC.memory final.memory (childBase q R base n) d
      stack hChildEnd (by intro a ha;exact hmPush a (Or.inl ha))
    rw [hSelectedMemory] at hp
    exact hp.trans (hChildValue.trans hS)
  have he : execute (inverseProgram scheme) (tSchur+(tCopy+2)+25) s = some final := by
    rw [show tSchur+(tCopy+2)+25 = tSchur+((tCopy+2)+25) by omega,
      execute_add,heSchur,Option.bind_some,execute_add,heCopy,Option.bind_some]
    exact hPush
  refine ⟨tSchur+(tCopy+2)+25,final,he,hFinalPc,by omega,hFinalN,hFinalBase,hFinalCursor,hFinalDepth,
    hInput,(parentSlot 12 (by decide)).trans hKSchur,(parentSlot 14 (by decide)).trans hP,
    (parentSlot 16 (by decide)).trans hQ,hWords,?_,?_,?_⟩
  · intro a ha hStackApart
    have hLow : slot base n 14 ≤ childBase q R base n := by
      have hb := source_slot_before_product base n d 14 hD (by decide)
      have he := product_output_before_child q R base n d hD
      omega
    have hCopyApart : a < childBase q R base n ∨ childBase q R base n+2*d*d ≤ a := by omega
    have hSchurApart : a < slot base n 14 ∨ childBase q R base n ≤ a := by omega
    exact (hmPush a hStackApart).trans ((congrFun hSelectedMemory a).trans
      ((hmCopy a hCopyApart).trans (hmSchur a hSchurApart)))
  · intro i hi
    exact (hiPush i hi).trans ((selectedIndex i hi).trans ((hiCopy i (by omega) (by omega)).trans
      (hiSchur i (by omega) (by omega))))
  · intro i hi
    exact (hrPush i (by omega)).trans ((congrFun hSelectedReal i).trans ((hrCopy i (by omega)).trans (hrSchur i hi)))

end NLAPositiveInverseSecondDescent
