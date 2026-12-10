module

public import SpectralRegularisation.Implementation.UniformGramInverseRootSetupWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInversePreparation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAMatrixMemoryRefinement
open NLAIdentityPaddingRefinement
open scoped ComplexConjugate

def preparationSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program paddingArguments,NLAIdentityPaddingProgram.paddingProgram,
  program transposeArguments,NLAMatrixConjugateTranspose.transposeProgram,
  program gramArguments,NLAUniformMatrixRoot.rootProgram scheme]

def gramEnd (q R n N a out : ℕ) : ℕ := NLAUniformMatrixRoot.workspaceEnd q R N
  (transposeBase n N a out) (freshBase n a out) (gramBase n N a out)

theorem preparation_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n N level a out : ℕ) (hN : n ≤ N) (s : MachineState)
    (h : Caches q R n N level a out s) (hz : s.indices 1110 = 0) :
    ∃ ticks final, ChainExecution (preparationSources scheme) s ticks final ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R N+150*(N*N+1) ∧
      Caches q R n N level a out final ∧ final.indices 1110 = 0 ∧
      readMatrix final.memory (gramBase n N a out) N =
        (paddedIdentity n N hN (readMatrix s.memory a n))ᴴ*paddedIdentity n N hN (readMatrix s.memory a n) ∧
      readMatrix final.memory (transposeBase n N a out) N =
        (paddedIdentity n N hN (readMatrix s.memory a n))ᴴ ∧
      (∀ x, x < freshBase n a out ∨ gramEnd q R n N a out ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let padArgs := run paddingArguments {s with pc := 0}
  obtain ⟨hePadArgs,hhPadArgs,hpPadArgs⟩ := program_correct paddingArguments {s with pc := 0} rfl
  have hPadValues : padArgs.indices 1100 = n ∧ padArgs.indices 1101 = N ∧ padArgs.indices 1102 = a ∧
      padArgs.indices 1103 = freshBase n a out := by
    simp [padArgs,paddingArguments,run,applyAssignment,value,destination,h.rawOrder,h.capacity,h.rawSource,h.fresh,hz]
  have padArgumentIndex (i : ℕ) (hi : 1250 ≤ i) : padArgs.indices i = s.indices i := by
    apply run_index_outside
    simp [paddingArguments,destination]
    omega
  have hPadMemory : padArgs.memory = s.memory := run_memory _ _
  have hPadReal : padArgs.registers = s.registers := run_reals _ _
  have hPadZero : padArgs.indices 1110 = 0 := by simp [padArgs,paddingArguments,run,applyAssignment,value,destination,hz]
  obtain ⟨tPad,padded,hePad,hhPad,hpPad,htPad,hPadValue,hmPad,hiPad,hrPad⟩ :=
    NLAIdentityPaddingProgram.paddingProgram_correct n N a (freshBase n a out) hN {padArgs with pc := 0}
      rfl hPadValues.1 hPadValues.2.1 hPadValues.2.2.1 hPadValues.2.2.2 (le_max_left _ _)
  rw [hPadMemory] at hPadValue
  have hPadded : Caches q R n N level a out padded := h.transfer
    (by intro i hi hHigh;exact (hiPad i (by omega)).trans (padArgumentIndex i hi))
  have hPaddedZero : padded.indices 1110 = 0 := (hiPad 1110 (by decide)).trans hPadZero
  let transposeArgs := run transposeArguments {padded with pc := 0}
  obtain ⟨heTransposeArgs,hhTransposeArgs,hpTransposeArgs⟩ := program_correct transposeArguments {padded with pc := 0} rfl
  have hTransposeValues : transposeArgs.indices 0 = N ∧ transposeArgs.indices 16 = freshBase n a out ∧
      transposeArgs.indices 17 = transposeBase n N a out := by
    simp [transposeArgs,transposeArguments,run,applyAssignment,value,destination,hPadded.capacity,hPadded.fresh,
      hPadded.transpose,hPaddedZero]
  have transposeArgumentIndex (i : ℕ) (hi : 1250 ≤ i) : transposeArgs.indices i = padded.indices i := by
    apply run_index_outside
    simp [transposeArguments,destination]
    omega
  have hTransposeMemory : transposeArgs.memory = padded.memory := run_memory _ _
  have hTransposeReal : transposeArgs.registers = padded.registers := run_reals _ _
  have hTransposeZero : transposeArgs.indices 1110 = 0 := by
    simp [transposeArgs,transposeArguments,run,applyAssignment,value,destination,hPaddedZero]
  have hSeparate : freshBase n a out+2*(N*N) ≤ transposeBase n N a out := by unfold transposeBase;nlinarith
  obtain ⟨transposed,heTranspose,hhTranspose,hpTranspose,hAH,hmTranspose,hiTranspose,hrTranspose⟩ :=
    NLAMatrixConjugateTranspose.transposeProgram_correct N (freshBase n a out) (transposeBase n N a out)
      {transposeArgs with pc := 0} rfl hTransposeValues.1 hTransposeValues.2.1 hTransposeValues.2.2 (Or.inl hSeparate)
  rw [hTransposeMemory,hPadValue] at hAH
  have hA := NLAMatrixPaddingMemory.readMatrix_low_frame transposeArgs.memory transposed.memory (freshBase n a out) N
    (transposeBase n N a out) (by simpa only [Nat.mul_assoc] using hSeparate)
      (by intro x hx;exact hmTranspose x (Or.inl hx))
  rw [hTransposeMemory,hPadValue] at hA
  have hTransposed : Caches q R n N level a out transposed := hPadded.transfer
    (by intro i hi hHigh;exact (hiTranspose i (by omega) (by omega)).trans (transposeArgumentIndex i hi))
  have hTransposedZero : transposed.indices 1110 = 0 := (hiTranspose 1110 (by decide) (by decide)).trans hTransposeZero
  let gramArgs := run gramArguments {transposed with pc := 0}
  obtain ⟨heGramArgs,hhGramArgs,hpGramArgs⟩ := program_correct gramArguments {transposed with pc := 0} rfl
  have hGramValues : gramArgs.indices 1004 = N ∧ gramArgs.indices 1005 = transposeBase n N a out ∧
      gramArgs.indices 1006 = freshBase n a out ∧ gramArgs.indices 1007 = gramBase n N a out := by
    simp [gramArgs,gramArguments,run,applyAssignment,value,destination,hTransposed.capacity,hTransposed.transpose,
      hTransposed.fresh,hTransposed.gram,hTransposedZero]
  have gramArgumentIndex (i : ℕ) (hi : 1250 ≤ i) : gramArgs.indices i = transposed.indices i := by
    apply run_index_outside
    simp [gramArguments,destination]
    omega
  have hGramMemory : gramArgs.memory = transposed.memory := run_memory _ _
  have hGramReal : gramArgs.registers = transposed.registers := run_reals _ _
  have hGramZero : gramArgs.indices 1110 = 0 := by
    simp [gramArgs,gramArguments,run,applyAssignment,value,destination,hTransposedZero]
  obtain ⟨tGram,final,heGram,hhGram,hpGram,htGram,hGramValue,hmGram,hiGram,hrGram⟩ :=
    NLAUniformMatrixRoot.rootProgram_correct scheme hq N (transposeBase n N a out) (freshBase n a out) (gramBase n N a out)
      {gramArgs with pc := 0} rfl hGramValues.1 hGramValues.2.1 hGramValues.2.2.1 hGramValues.2.2.2
  rw [hGramMemory,hAH,hA] at hGramValue
  have hRawCover := NLAMatrixRootSetup.rawEnd_covers N (transposeBase n N a out) (freshBase n a out) (gramBase n N a out)
  have hRawHigh : gramBase n N a out ≤ NLAMatrixRootSetup.rawEnd N (transposeBase n N a out) (freshBase n a out) (gramBase n N a out) := by omega
  have hEndCover : gramBase n N a out+2*N*N ≤ gramEnd q R n N a out := by
    exact hRawCover.2.2.trans (by dsimp only [gramEnd,NLAUniformMatrixRoot.workspaceEnd];omega)
  have hAHBefore : transposeBase n N a out+2*N*N ≤ gramBase n N a out := by unfold transposeBase gramBase;ring_nf;omega
  have hAHFinal := NLAMatrixPaddingMemory.readMatrix_low_frame gramArgs.memory final.memory (transposeBase n N a out) N
    (gramBase n N a out) hAHBefore (by intro x hx;exact hmGram x (Or.inl hx) (Or.inl (hx.trans_le hRawHigh)))
  rw [hGramMemory,hAH] at hAHFinal
  have hFinal : Caches q R n N level a out final := hTransposed.transfer
    (by intro i hi hHigh;exact (hiGram i (by omega)).trans (gramArgumentIndex i hi))
  have hTail := ChainExecution.cons (NLAUniformMatrixRoot.rootProgram scheme) [] gramArgs final final tGram 0 heGram hhGram (ChainExecution.nil final)
  have hGramArgTail := ChainExecution.cons (program gramArguments) _ transposed gramArgs final 4 _ heGramArgs hhGramArgs hTail
  have hTransposeTail := ChainExecution.cons NLAMatrixConjugateTranspose.transposeProgram _ transposeArgs transposed final
    (13*N*N+7*N+7) _ heTranspose hhTranspose hGramArgTail
  have hTransposeArgTail := ChainExecution.cons (program transposeArguments) _ padded transposeArgs final 3 _ heTransposeArgs hhTransposeArgs hTransposeTail
  have hPadTail := ChainExecution.cons NLAIdentityPaddingProgram.paddingProgram _ padArgs padded final tPad _ hePad hhPad hTransposeArgTail
  have hTrace := ChainExecution.cons (program paddingArguments) _ s padArgs final 4 _ hePadArgs hhPadArgs hPadTail
  let ticks := tPad+(13*N*N+7*N+7)+tGram+17
  refine ⟨ticks,final,?_,?_,hFinal,(hiGram 1110 (by decide)).trans hGramZero,hGramValue,hAHFinal,?_,?_,?_⟩
  · simpa only [preparationSources,ticks,show 4+1+(tPad+1+(3+1+(13*N*N+7*N+7+1+(4+1+(tGram+1+0))))) =
      tPad+(13*N*N+7*N+7)+tGram+17 by omega] using hTrace
  · change ticks ≤ _
    have hGramClock : tGram ≤ NLAUniformMatrixRoot.rootClock q R N := htGram
    have hNSquare : N ≤ N*N+1 := (Nat.le_mul_self N).trans (Nat.le_add_right _ _)
    dsimp only [ticks]
    nlinarith only [htPad,hGramClock,hNSquare]
  · intro x hx
    have hPadEnd : freshBase n a out+4*N*N ≤ gramEnd q R n N a out := by
      unfold gramBase at hEndCover
      nlinarith only [hEndCover]
    have hTransEnd : transposeBase n N a out+2*(N*N) ≤ gramEnd q R n N a out := by nlinarith only [hAHBefore,hEndCover]
    have hGramApart : x < gramBase n N a out ∨ gramBase n N a out+2*N*N ≤ x := by
      have hLow : freshBase n a out ≤ gramBase n N a out := by unfold gramBase;omega
      omega
    have hWorkspaceApart : x < NLAMatrixRootSetup.rawEnd N (transposeBase n N a out) (freshBase n a out) (gramBase n N a out) ∨
        gramEnd q R n N a out ≤ x := by
      have hLow : freshBase n a out ≤ gramBase n N a out := by unfold gramBase;omega
      omega
    have hTransApart : x < transposeBase n N a out ∨ transposeBase n N a out+2*(N*N) ≤ x := by
      have hLow : freshBase n a out ≤ transposeBase n N a out := by unfold transposeBase;omega
      omega
    have hPadApart : x < freshBase n a out ∨ freshBase n a out+4*N*N ≤ x := by omega
    exact (hmGram x hGramApart hWorkspaceApart).trans ((congrFun hGramMemory x).trans
      ((hmTranspose x hTransApart).trans ((congrFun hTransposeMemory x).trans
        ((hmPad x hPadApart).trans (congrFun hPadMemory x)))))
  · intro i hi
    exact (hiGram i (by omega)).trans ((gramArgumentIndex i (by omega)).trans
      ((hiTranspose i (by omega) (by omega)).trans ((transposeArgumentIndex i (by omega)).trans
        ((hiPad i (by omega)).trans (padArgumentIndex i (by omega))))))
  · intro i hi
    exact (hrGram i hi).trans ((congrFun hGramReal i).trans ((hrTranspose i (by omega)).trans
      ((congrFun hTransposeReal i).trans ((hrPad i hi).trans (congrFun hPadReal i)))))

end NLAUniformGramInversePreparation
