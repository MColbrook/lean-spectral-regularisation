module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroInitializationWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungCommonZeroProgram NLABrentKungCommonZeroSetup NLABrentKungCommonZeroData
  NLABrentKungCommonZeroAlgebra NLABrentKungCommonZeroInitialization

def commonClock (power NF e : ℕ) : ℝ :=
  ((reductionAssignments power).length+1 : ℕ)+
    (NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NF (e+1) e+19*e+50 : ℕ)+
    (gcdAssignments.length+1 : ℕ)+NLABrentKungInverseRepresentativeCost.gcdClock power e+5

/-- Execute reduction, actual normalized GCD and the returned-count branch.
No root, gcd, remainder or decision certificate is an input. The monic D table
is an ordinary input here; the separate raw saturation prefix derives it. -/
theorem commonZeroProgram_correct (power NF e fbase dbase B : ℕ) (hPower : 0 < power)
    (f D : Polynomial ℂ) (hf : f.degree < (NF : WithBot ℕ))
    (hD : D.Monic) (hDegree : D.natDegree=e)
    (hFBefore : fbase+2*NF ≤ B) (hDBefore : dbase+2*(e+1) ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NF e fbase dbase B initial)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i)
    (hDWords : ∀ i < e+1,readComplex initial.memory dbase i=D.coeff i) :
    ∃ ticks final,execute (commonZeroProgram power) ticks initial=some final ∧
      Halted (commonZeroProgram power) final ∧ final.pc=address power 5 ∧
      final.indices 28090=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 28090=1 ↔ ∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      (final.indices 28090=0 ↔ ¬∃ z,D.IsRoot z ∧ f.IsRoot z) ∧
      final.indices 0=(commonGcd D f).natDegree+1 ∧
      (commonGcd D f).Monic ∧
      (∀ i < (commonGcd D f).natDegree+1,
        readComplex final.memory (final.indices 15) i=(commonGcd D f).coeff i) ∧
      B ≤ final.indices 15 ∧
      final.indices 15+2*((commonGcd D f).natDegree+1) ≤ final.indices 18 ∧
      (∀ x,x < B ∨ final.indices 18 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,28200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ commonClock power NF e := by
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ti,ready,hInitialRun,hReadyPc,hCache,hResidue,hDivisor,hInitialMemory,
      hInitialIndices,hInitialReals,hInitialClock⟩:=
    initial_prefix power NF e fbase dbase B hk f D hf hD hDegree hFBefore hDBefore
      initial hpc hInput hFWords hDWords
  let args:=prepared power 2 3 gcdAssignments ready
  have hArgsRun:=setup_execution power 2 3 gcdAssignments (by decide) rfl ready hReadyPc
  have hArgsMem : args.memory=ready.memory:=prepared_memory _ _ _ _ _
  have hCache0 : Cache power NF e fbase dbase B {ready with pc:=0} :=
    ⟨⟨hCache.numerator_count,hCache.numerator,hCache.degree,hCache.divisor,hCache.arena⟩,
      hCache.divisor_count,hCache.gcd_arena⟩
  obtain ⟨hN,hR,hDBase,hRBase,hArena⟩:=gcd_values power NF e fbase dbase B {ready with pc:=0} hCache0
  have hBuffers:=ordered_buffers power NF e B
  have hLow : B ≤ gcdArena power NF e B := by dsimp [reductionArena] at hBuffers;omega
  obtain ⟨tg,middle,hGcdRun,hMiddlePc,hGcdCount,hGcdWords,hGcdLow,hGcdSpan,hGcdMemory,
      hGcdIndices,hGcdReals,hGcdClock⟩:=
    NLABrentKungCommonZeroGcdCall.gcd_trace power e dbase B (gcdArena power NF e B) hPower
      D f hD hDegree args rfl hN hR hDBase hRBase hArena (hDBefore.trans hLow)
      (by rw [hBuffers.1];exact hBuffers.2)
      (by simpa only [hArgsMem] using hDivisor) (by simpa only [hArgsMem] using hResidue)
  let final:=callResult power 4 5 (flagResult {middle with pc:=0})
  have hFlagRun : execute (commonZeroProgram power) (3+1) middle=some final :=
    execute_call power 4 5 flagProgram (by decide) rfl middle _ hMiddlePc 3
      (flag_execute _ rfl) (flag_halted _)
  have hPcFinal : final.pc=address power 5 := rfl
  have hFlag : final.indices 28090=(if 0<(commonGcd D f).natDegree then 1 else 0) := by
    change (flagResult {middle with pc:=0}).indices 28090=_
    simp only [flagResult,Function.update_self]
    have hIff : (1<middle.indices 0) ↔ 0<(commonGcd D f).natDegree := by rw [hGcdCount];omega
    simp only [hIff]
  have hFlagFrame (i : ℕ) (hi : i≠28090) (hj : i≠28191) : final.indices i=middle.indices i := by
    change (flagResult {middle with pc:=0}).indices i=middle.indices i
    exact flag_indices {middle with pc:=0} i hi hj
  have hFlagCount : final.indices 0=middle.indices 0 := hFlagFrame 0 (by decide) (by decide)
  have hFlagBase : final.indices 15=middle.indices 15 := hFlagFrame 15 (by decide) (by decide)
  have hFlagEnd : final.indices 18=middle.indices 18 := hFlagFrame 18 (by decide) (by decide)
  have hFinalMem : final.memory=middle.memory := rfl
  have hAgreement:=commonGcd_positive_iff D f hD.ne_zero
  refine ⟨ti+(gcdAssignments.length+1)+tg+4,final,?_,root_halted _ _ hPcFinal,hPcFinal,hFlag,
    ?_,?_,hFlagCount.trans hGcdCount,commonGcd_monic D f hD.ne_zero,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,hInitialRun,Option.bind_some,hArgsRun,
      Option.bind_some,hGcdRun,Option.bind_some,hFlagRun]
  · rw [hFlag,←hAgreement]
    by_cases h : 0<(commonGcd D f).natDegree <;> simp [h]
  · rw [hFlag,←hAgreement]
    by_cases h : 0<(commonGcd D f).natDegree <;> simp [h]
  · intro i hi
    rw [hFlagBase,hFinalMem]
    exact hGcdWords i hi
  · rw [hFlagBase]
    exact hLow.trans hGcdLow
  · rw [hFlagBase,hFlagEnd]
    exact hGcdSpan
  · intro x hx
    have hG : x<gcdArena power NF e B ∨ middle.indices 18≤x := by
      rcases hx with h|h
      · exact Or.inl (h.trans_le hLow)
      · exact Or.inr (by rwa [hFlagEnd] at h)
    have hI : x<B ∨ gcdArena power NF e B≤x := by
      rcases hx with h|h
      · exact Or.inl h
      · rw [hFlagEnd] at h
        exact Or.inr (hGcdLow.trans (by omega))
    rw [hFinalMem,hGcdMemory x hG,hArgsMem,hInitialMemory x hI]
  · intro i hi
    have hFlagIndex : final.indices i=middle.indices i := hFlagFrame i (by omega) (by omega)
    exact hFlagIndex.trans ((hGcdIndices i (by omega)).trans
      ((prepared_index _ _ _ i _ ready (by simp [gcdAssignments,destination];omega)).trans
        (hInitialIndices i hi)))
  · intro i hi
    exact (hGcdReals i hi).trans ((congrFun (prepared_registers _ _ _ _ _) i).trans (hInitialReals i hi))
  · have hInit : (ti : ℝ) ≤ ((reductionAssignments power).length+1 : ℕ)+
        (NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NF (e+1) e+19*e+50 : ℕ) := by
      exact_mod_cast hInitialClock
    dsimp only [commonClock]
    push_cast at hInit ⊢
    linarith

end NLABrentKungCommonZeroExecution
end
