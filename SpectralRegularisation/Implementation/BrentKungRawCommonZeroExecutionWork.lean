module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroInitializationWork
public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroSetup NLABrentKungRawCommonZeroData
  NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationCost NLABrentKungCommonZeroAlgebra

def rawCommonClock (power NW NV NF dw dd : ℕ) : ℝ :=
  saturationClock power NW NV dw dd+NLABrentKungCommonZeroExecution.commonClock power NF dd+
    (saturationAssignments.length+commonAssignments.length+finishAssignments.length+5 : ℕ)

/-- Ordinary W/v/f arrays to a computed saturated modulus and a genuine
three-polynomial common-zero decision. Every D/M/gcd and branch is executed;
there is no prepared divisor, root list, inverse or decision input. -/
theorem rawCommonZeroProgram_correct (power NW NV NF wbase vbase fbase B : ℕ) (hPower : 0 < power)
    (W v f : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (rawCommonZeroProgram power) ticks initial=some final ∧
      Halted (rawCommonZeroProgram power) final ∧ final.pc=address power 5 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      final.indices 19=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 19=1 ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (final.indices 19=0 ↔ ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 20=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 21) i=D.coeff i) ∧
      final.indices 21+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,29200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ rawCommonClock power NW NV NF W.natDegree D.natDegree := by
  let M:=computedModulus W v
  let D:=computedDivisor W v
  obtain ⟨ti,ready,hInitialRun,hReadyPc,hReadyInputs,hFReady,hMonic,hCoprime,hDMonic,hFactor,
      hCount,hDegree,hDegreeLe,hMWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hInitialMemory,
      hInitialIndices,hInitialReals,hInitialClock⟩:=
    NLABrentKungRawCommonZeroInitialization.initial_prefix power NW NV NF wbase vbase fbase B hPower
      W v f hW hWSupport hVSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  let mb:=ready.indices 16
  let db:=ready.indices 27106
  let CB:=ready.indices 17
  have hMSpan : mb+2*(M.natDegree+1) ≤ CB := hSpan
  have hMBaseUp : mb ≤ CB := by omega
  have hDBefore : db+2*(D.natDegree+1) ≤ CB := hDSpan.trans hMBaseUp
  have hWorkLow : B ≤ CB := hBase.trans hMBaseUp
  let args:=prepared power 2 3 commonAssignments ready
  have hArgsRun:=setup_execution power 2 3 commonAssignments (by decide) rfl ready hReadyPc
  have hArgsMem : args.memory=ready.memory:=prepared_memory _ _ _ _ _
  obtain ⟨hCache,hCommonInputs⟩:=common_values power NW NV NF wbase vbase fbase B M.natDegree mb
    D.natDegree db CB ready hReadyInputs hCount hDegree rfl hDCount rfl rfl
  obtain ⟨tc,out,hCommonRun,hOutPc,hFlag,hYes,hNo,hGCount,hGMonic,hGWords,hGLow,hGSpan,
      hCommonMemory,hCommonIndices,hCommonReals,hCommonClock⟩:=
    NLABrentKungRawCommonZeroCall.common_trace power NF D.natDegree fbase db CB hPower f D hFSupport
      hDMonic rfl (hFBefore.trans hWorkLow) hDBefore args rfl hCommonInputs
      (by simpa only [hArgsMem] using hFReady) (by simpa only [hArgsMem] using hDWords)
  have hEndLow : CB ≤ out.indices 18 := by omega
  have hOutCache : Cache NW NV NF wbase vbase fbase B M.natDegree mb D.natDegree db CB out :=
    cache_of_frame _ _ _ _ _ _ _ _ _ _ _ _ args out hCache (fun i hi hu=>hCommonIndices i (by omega))
  have hOutCache0 : Cache NW NV NF wbase vbase fbase B M.natDegree mb D.natDegree db CB {out with pc:=0} :=
    ⟨⟨hOutCache.modulus_count,hOutCache.denominator_count,hOutCache.numerator_count,hOutCache.modulus,
      hOutCache.denominator,hOutCache.numerator,hOutCache.arena⟩,hOutCache.m_degree,hOutCache.m_base,
      hOutCache.m_count,hOutCache.d_count,hOutCache.d_base,hOutCache.work_base⟩
  let final:=prepared power 4 5 finishAssignments out
  have hFinishRun:=setup_execution power 4 5 finishAssignments (by decide) rfl out hOutPc
  obtain ⟨h0,h1,h16,h17,h18,h19,h20,h21⟩:=finish_values NW NV NF wbase vbase fbase B M.natDegree mb
    D.natDegree db CB (out.indices 18) (out.indices 28090) {out with pc:=0} hOutCache0 rfl rfl
  have hFinalPc : final.pc=address power 5 := rfl
  change final.indices 0=M.natDegree+1 at h0
  change final.indices 1=M.natDegree at h1
  change final.indices 16=mb at h16
  change final.indices 17=out.indices 18 at h17
  change final.indices 18=B at h18
  change final.indices 19=out.indices 28090 at h19
  change final.indices 20=D.natDegree+1 at h20
  change final.indices 21=db at h21
  have hFinalMem : final.memory=out.memory:=prepared_memory _ _ _ _ _
  have hRootIff : (∃ z,D.IsRoot z ∧ f.IsRoot z) ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z :=
    (commonGcd_positive_iff D f hDMonic.ne_zero).symm.trans (removed_common_zero_iff W f v hW)
  refine ⟨ti+(commonAssignments.length+1)+tc+(finishAssignments.length+1),final,?_,
    root_halted _ _ hFinalPc,hFinalPc,hMonic,hCoprime,hDMonic,hFactor,h0,h1,hDegreeLe,h19.trans hFlag,
    ?_,?_,?_,h20,?_,?_,?_,?_,h18,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,hInitialRun,Option.bind_some,hArgsRun,
      Option.bind_some,hCommonRun,Option.bind_some,hFinishRun]
  · rw [h19]
    exact hYes.trans hRootIff
  · rw [h19,←hRootIff]
    exact hNo
  · intro i hi
    rw [h16,hFinalMem,NLAPolynomialPadCopy.readComplex_congr mb i
      (hCommonMemory _ (Or.inl (by omega))) (hCommonMemory _ (Or.inl (by omega))),hArgsMem]
    exact hMWords i hi
  · intro i hi
    rw [h21,hFinalMem,NLAPolynomialPadCopy.readComplex_congr db i
      (hCommonMemory _ (Or.inl (by omega))) (hCommonMemory _ (Or.inl (by omega))),hArgsMem]
    exact hDWords i hi
  · rw [h21,h16]
    exact hDSpan
  · rw [h16]
    exact hBase
  · rw [h16,h17]
    exact hMSpan.trans hEndLow
  · intro x hx
    have hCommon : x<CB ∨ out.indices 18≤x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le hWorkLow)
      · exact Or.inr (by rwa [h17] at h)
    have hOld : x<B ∨ CB≤x := by
      rcases hx with h|h
      · exact Or.inl h
      · rw [h17] at h
        exact Or.inr (hEndLow.trans h)
    rw [hFinalMem,hCommonMemory x hCommon,hArgsMem,hInitialMemory x hOld]
  · intro i hi
    exact (prepared_index _ _ _ i _ out (by simp [finishAssignments,destination];omega)).trans
      ((hCommonIndices i (by omega)).trans
        ((prepared_index _ _ _ i _ ready (by simp [commonAssignments,destination];omega)).trans
          (hInitialIndices i (by omega))))
  · intro i hi
    exact (congrFun (prepared_registers _ _ _ _ _) i).trans
      ((hCommonReals i hi).trans ((congrFun (prepared_registers _ _ _ _ _) i).trans (hInitialReals i hi)))
  · dsimp only [rawCommonClock]
    push_cast at hInitialClock ⊢
    linarith

end NLABrentKungRawCommonZeroExecution
end
