module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeGcdPrefixWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeInversePrefix
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeInitialization NLABrentKungInverseRepresentativeGcdPrefix NLABrentKungInverseRepresentativeCost
  NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale

/-- From ordinary monic-modulus and raw denominator words, the fixed code
reduces the denominator and computes a genuine inverse representative.
Only the genuine mathematical coprimality guard is retained. -/
theorem inverse_prefix (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e a b m B : ℕ) (hPower : 0 < power)
    (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hInputs : Inputs NP NV e a b m B s)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    let T:=partialTransform 0 M (v%M)
    let Bpoly:=scaledPolynomial T.b (act T M (v%M)).1.leadingCoeff
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 4 ∧ Cache power NP NV e a b m B final ∧
      final.indices 17=2*((e+1)+e) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      Bpoly.degree < (final.indices 17 : WithBot ℕ) ∧ M∣v*Bpoly-1 ∧
      final.indices 19=final.indices 15+4*final.indices 17 ∧
      final.indices 19+2*final.indices 17=final.indices 18 ∧ B ≤ final.indices 18 ∧
      (∀ x,x < B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ (reductionClock power NV e : ℝ)+(gcdAssignments.length+1 : ℕ)+gcdClock power e+1 := by
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨ti,ready,hi,hPc,hCache,hRWords,hInitialMem,hInitialIndices,hInitialReals,hClock⟩:=
    initial_prefix backend power NP NV e a b m B hk v M hv hM hDegree hb hm s hpc hInputs hVWords hMWords
  have hMReady (i : ℕ) (hi : i < e+1) : readComplex ready.memory m i=M.coeff i := by
    rw [NLAPolynomialPadCopy.readComplex_congr m i
      (hInitialMem _ (Or.inl (by omega))) (hInitialMem _ (Or.inl (by omega)))]
    exact hMWords i hi
  obtain ⟨tg,final,hg,hFinalPc,hFinalCache,hCap,hWords,hSupport,hRelation,hPtr,hEnd,hGrows,hMem,hIndices,hReals,hGcdClock⟩:=
    gcd_prefix backend power NP NV e a b m B hPower M v hM hDegree hCoprime hm ready hPc hCache hMReady hRWords
  have hLow : B ≤ gcdArena power NV e B := by dsimp [gcdArena,reductionArena];omega
  refine ⟨ti+tg,final,?_,hFinalPc,hFinalCache,hCap,hWords,hSupport,hRelation,hPtr,hEnd,hLow.trans hGrows,?_,?_,?_,?_⟩
  · rw [execute_add,hi,Option.bind_some,hg]
  · intro x hx
    have hNext : x < gcdArena power NV e B ∨ final.indices 18 ≤ x := hx.imp (fun h=>h.trans_le hLow) id
    have hOld : x < B ∨ gcdArena power NV e B ≤ x := hx.imp id (fun h=>hGrows.trans h)
    rw [hMem x hNext,hInitialMem x hOld]
  · intro i hi
    exact (hIndices i hi).trans (hInitialIndices i hi)
  · intro i hi
    exact (hReals i hi).trans (hInitialReals i (by omega))

  · have hInitialClock : (ti : ℝ) ≤ reductionClock power NV e := by exact_mod_cast hClock
    push_cast at hGcdClock ⊢
    linarith

end NLABrentKungInverseRepresentativeInversePrefix
end
