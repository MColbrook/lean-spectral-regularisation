module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildNegative
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildSetup

theorem negative_prefix_trace (d : Data) (s : MachineState) (h : Inputs d s) (hLayout : Layout d) :
    ∃ ticks final, ChainExecution prefixSources s ticks final ∧
      ticks ≤ 26*d.n*d.n+allocationArguments.length+20 ∧
      Caches d final ∧ NLAStructuredInverseSchurProgram.Inputs (syntheticData d) final ∧
      readRect final.memory (negativeBase d) d.n d.n = -readRect s.memory d.k d.n d.n ∧
      (∀ x, x < d.base ∨ syntheticBase d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨allocated,heA,hCacheA,hSynA,hCountA,hBaseA,hmA,hrA,hiA⟩ := allocation_trace d s h
  obtain ⟨tz,zeroed,heZ,hhZ,hpZ,htZ,hZeros,hmZ,hCountZ,hEndZ,hiZ,hrZ⟩ :=
    NLAMemoryZero.zeroProgram_correct (squareWords d) (zeroBase d) {allocated with pc := 0}
      rfl hCountA hBaseA
  have hCacheZ : Caches d zeroed := Caches.transfer d hCacheA (by intro i hlo hhi;exact hiZ i (by omega))
  have hSynZ : NLAStructuredInverseSchurProgram.Inputs (syntheticData d) zeroed :=
    NLAStructuredInverseSchurSetup.Inputs.transfer (syntheticData d) hSynA
      (by intro i hlo hhi;exact hiZ i (by omega))
  have hZero : readRect zeroed.memory (zeroBase d) d.n d.n = 0 :=
    NLAMatrixMemoryRefinement.readMatrix_zero zeroed.memory (zeroBase d) d.n hZeros
  have hKBefore := hLayout (d.k,squareWords d) (by simp [rawSpans])
  have hK : readRect zeroed.memory d.k d.n d.n = readRect s.memory d.k d.n d.n := by
    apply NLASkinnyDenseSetup.readRect_low_frame s.memory zeroed.memory d.k d.n d.n d.base hKBefore
    intro x hx
    exact (hmZ x (Or.inl hx)).trans (congrFun hmA x)
  let arguments := run negateArguments {zeroed with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct negateArguments {zeroed with pc := 0} rfl
  have hArgs : arguments.indices 0 = squareWords d ∧ arguments.indices 15 = zeroBase d ∧
      arguments.indices 16 = d.k ∧ arguments.indices 17 = negativeBase d := by
    simp [arguments,negateArguments,run,applyAssignment,value,destination,
      hCacheZ.words_eq,hCacheZ.zero,hCacheZ.zeroBase_eq,hCacheZ.negative_eq,hCacheZ.k_eq]
  have hArgsFrame (i : ℕ) (hi : 4200 ≤ i) : arguments.indices i = zeroed.indices i := by
    apply run_index_outside
    simp [negateArguments,destination]
    omega
  have hLeft : zeroBase d+2*d.n*d.n ≤ negativeBase d := le_rfl
  have hRight : d.k+2*d.n*d.n ≤ negativeBase d := hKBefore.trans (by simp [negativeBase])
  obtain ⟨ts,final,heS,hhS,hpS,htS,hNeg,hmS,hCountS,hiS,hrS⟩ :=
    NLARealWordSubtractRect.subtractProgram_rectangular_correct d.n d.n (zeroBase d) d.k (negativeBase d)
      {arguments with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2 (Or.inr hLeft) (Or.inr hRight)
  have hmArgs : arguments.memory = zeroed.memory := run_memory _ _
  have hrArgs : arguments.registers = zeroed.registers := run_reals _ _
  rw [hmArgs,hZero,hK,zero_sub] at hNeg
  have hTail := ChainExecution.cons NLARealWordSubtract.subtractProgram [] arguments final final ts 0 heS hhS (ChainExecution.nil final)
  have hSubtract := ChainExecution.cons (program negateArguments) _ zeroed arguments final negateArguments.length _ heArgs hhArgs hTail
  have hZeroTail := ChainExecution.cons NLAMemoryZero.zeroProgram _ allocated zeroed final tz _ heZ hhZ hSubtract
  have hAll := NLAMatrixLinearForms.chainExecution_append heA hZeroTail
  refine ⟨allocationArguments.length+1+(tz+1+(negateArguments.length+1+(ts+1+0))),final,?_,?_,?_,?_,hNeg,?_,?_,?_⟩
  · simpa only [prefixSources,List.cons_append,List.nil_append] using hAll
  · have hLength : negateArguments.length = 4 := rfl
    rw [hLength]
    dsimp only [squareWords] at htZ
    nlinarith only [htZ,htS]
  · exact Caches.transfer d hCacheZ
      (by intro i hlo hhi;exact (hiS i (by omega)).trans (hArgsFrame i (by omega)))
  · exact NLAStructuredInverseSchurSetup.Inputs.transfer (syntheticData d) hSynZ
      (by intro i hlo hhi;exact (hiS i (by omega)).trans (hArgsFrame i hlo))
  · intro x hx
    have hZeroApart : x < zeroBase d ∨ zeroBase d+squareWords d ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right
        dsimp only [syntheticBase,negativeBase,zeroBase] at *
        omega
    have hSubApart : x < negativeBase d ∨ negativeBase d+2*d.n*d.n ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le (by simp [negativeBase]))
      · exact Or.inr hx
    exact (hmS x hSubApart).trans ((congrFun hmArgs x).trans ((hmZ x hZeroApart).trans (congrFun hmA x)))
  · intro i hi
    exact (hiS i (by omega)).trans ((hArgsFrame i (by omega)).trans ((hiZ i (by omega)).trans (hiA i hi)))
  · intro i hi
    exact (hrS i (by omega)).trans ((congrFun hrArgs i).trans ((hrZ i (by omega)).trans (congrFun hrA i)))

end NLAStructuredInverseAfterChildNegative
