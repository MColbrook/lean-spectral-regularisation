module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeCharacteristicCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeTransport NLABrentKungInverseRepresentativeInversePrefix
  NLABrentKungInverseRepresentativeCharacteristicCall NLABrentKungTraceFunctional
  NLABrentKungInverseRepresentativeCost

/-- One fixed ordinary-input program computes the inverse representative
it uses, then the full trace/exponential characteristic. There is no supplied
inverse, intermediate table, root list, capacity or successful trace. -/
theorem inverseRepresentativeProgram_correct (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e a b m B : ℕ) (hPower : 0 < power) (he : 0 < e)
    (f v M : Polynomial ℂ) (hf : f.degree < (NP : WithBot ℕ)) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (ha : a+2*NP ≤ B) (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NV e a b m B s)
    (hFWords : ∀ i < NP,readComplex s.memory a i=f.coeff i)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      Halted (inverseRepresentativeProgram backend power) final ∧
      final.pc=address backend power 6 ∧ final.indices 0=e+1 ∧
      (∀ i < e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ inverseClock backend power NP NV e := by
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ti,inverseState,hInverseRun,hInversePc,hCache,hCap,hInverseWords,hInverseSupport,
      hInverseRelation,hInverseBase,hInverseEnd,hGrow,hInverseMem,hInverseIndices,hInverseReals,hInverseClock⟩:=
    inverse_prefix backend power NP NV e a b m B hPower v M hv hM hDegree hCoprime hb hm s hpc hInputs hVWords hMWords
  let args:=prepared backend power 4 5 representativeAssignments inverseState
  have hArgsRun:=setup_execution backend power 4 5 representativeAssignments (by decide) rfl inverseState hInversePc
  have hArgsMem : args.memory=inverseState.memory:=prepared_memory _ _ _ _ _ _
  obtain ⟨hNP,hCount,hE,hA,hInv,hMod,hFront⟩:=representative_values NP NV e a b m B
    (inverseState.indices 17) (inverseState.indices 19) (inverseState.indices 18) {inverseState with pc:=0}
    (inputs_of_frame _ _ _ _ _ _ _ inverseState _ hCache.toInputs (by intro i hi;rfl)) rfl rfl rfl
  have hRepInputs : NLABrentKungRepresentativeSetup.Inputs NP (inverseState.indices 17) e a
      (inverseState.indices 19) m (inverseState.indices 18) args :=
    ⟨hNP,hCount,hE,hA,hInv,hMod,hFront⟩
  have hFInverse (i : ℕ) (hi : i < NP) : readComplex inverseState.memory a i=f.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr a i
      (hInverseMem _ (Or.inl (by omega))) (hInverseMem _ (Or.inl (by omega)))]
    exact hFWords i hi
  have hMInverse (i : ℕ) (hi : i < e+1) : readComplex inverseState.memory m i=M.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr m i
      (hInverseMem _ (Or.inl (by omega))) (hInverseMem _ (Or.inl (by omega)))]
    exact hMWords i hi
  obtain ⟨roots,hRoots,hNonzero,tc,final,hCharRun,hFinalPc,hCountOut,hWords,hBase,hSpan,hMem,hIndices,hReals,hCharClock⟩:=
    characteristic_trace backend power NP (inverseState.indices 17) e a (inverseState.indices 19) m
      (inverseState.indices 18) hk he (ha.trans hGrow) (le_of_eq hInverseEnd) (hm.trans hGrow)
      f _ v M hf hInverseSupport hM hDegree hInverseRelation args rfl hRepInputs
      (by simpa only [hArgsMem] using hFInverse) (by simpa only [hArgsMem] using hInverseWords)
      (by simpa only [hArgsMem] using hMInverse)
  refine ⟨roots,hRoots,hNonzero,ti+(representativeAssignments.length+1)+tc,final,?_,
    root_halted backend power final hFinalPc,hFinalPc,hCountOut,hWords,hGrow.trans hBase,hSpan,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,hInverseRun,Option.bind_some,hArgsRun,Option.bind_some,hCharRun]
  · intro x hx
    have hEndGrow : inverseState.indices 18 ≤ final.indices 17 := by omega
    have hNew : x < inverseState.indices 18 ∨ final.indices 17 ≤ x := hx.imp (fun h=>h.trans_le hGrow) id
    have hOld : x < B ∨ inverseState.indices 18 ≤ x := hx.imp id (fun h=>hEndGrow.trans h)
    rw [hMem x hNew,hArgsMem,hInverseMem x hOld]
  · intro i hi
    exact (hIndices i (by omega)).trans
      ((prepared_index _ _ _ _ _ _ _ (by simp [representativeAssignments,destination];omega)).trans
        (hInverseIndices i hi))
  · intro i hi
    exact (hReals i (by omega)).trans
      ((congrFun (prepared_registers backend power 4 5 representativeAssignments inverseState) i).trans
        (hInverseReals i hi))

  · have hCharBound : (tc : ℝ) ≤ NLABrentKungRepresentativeExecution.representativeClock
        backend (2^power) NP (2*((e+1)+e)) e+1 := by
      simpa only [hCap] using hCharClock
    dsimp only [inverseClock]
    push_cast at hInverseClock hCharBound ⊢
    linarith

end NLABrentKungInverseRepresentativeExecution
end
