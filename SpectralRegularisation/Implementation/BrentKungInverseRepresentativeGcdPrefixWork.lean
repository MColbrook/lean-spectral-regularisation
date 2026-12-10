module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeInitializationWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeGcdPrefix
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeTransport NLABrentKungInverseRepresentativeGcdCall NLABrentKungInverseRepresentativeCost
  NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale

/-- Charged GCD argument setup and actual GCD return from the computed
remainder table. The loop frontier and inverse-row pointer are outputs. -/
theorem gcd_prefix (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e a b m B : ℕ) (hPower : 0 < power)
    (M v : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=address backend power 2)
    (hCache : Cache power NP NV e a b m B s)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i)
    (hRWords : ∀ i < e,readComplex s.memory B i=(v%M).coeff i) :
    let T:=partialTransform 0 M (v%M)
    let Bpoly:=scaledPolynomial T.b (act T M (v%M)).1.leadingCoeff
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 4 ∧ Cache power NP NV e a b m B final ∧
      final.indices 17=2*((e+1)+e) ∧
      (∀ i < final.indices 17,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      Bpoly.degree < (final.indices 17 : WithBot ℕ) ∧ M∣v*Bpoly-1 ∧
      final.indices 19=final.indices 15+4*final.indices 17 ∧
      final.indices 19+2*final.indices 17=final.indices 18 ∧
      gcdArena power NV e B ≤ final.indices 18 ∧
      (∀ x,x < gcdArena power NV e B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ (gcdAssignments.length+1 : ℕ)+gcdClock power e+1 := by
  let args:=prepared backend power 2 3 gcdAssignments s
  have hArgsExec:=setup_execution backend power 2 3 gcdAssignments (by decide) rfl s hpc
  have hArgsMem : args.memory=s.memory:=prepared_memory _ _ _ _ _ _
  have hArgsCache : Cache power NP NV e a b m B args :=
    cache_of_frame _ _ _ _ _ _ _ _ s args hCache (fun i hi=>
      prepared_index _ _ _ _ _ _ _ (by simp [gcdAssignments,destination];omega))
  obtain ⟨hN,hCount,hMBase,hRBase,hArena⟩:=gcd_values power NP NV e a b m B {s with pc:=0}
    (cache_of_frame _ _ _ _ _ _ _ _ s _ hCache (by intro i hi;rfl))
  have hLow : B ≤ gcdArena power NV e B := by
    dsimp [gcdArena,reductionArena]
    omega
  have hRBefore : B+2*e ≤ gcdArena power NV e B := (ordered_buffers power NV e B).2
  obtain ⟨ticks,result,hr,hPc,hCap,hWords,hSupport,hRelation,hPtr,hEnd,hLower,hMem,hIndices,hReals,hClock⟩:=
    gcd_trace backend power e m B (gcdArena power NV e B) hPower M v hM hDegree hCoprime
      args rfl hN hCount hMBase hRBase hArena (hm.trans hLow) hRBefore
      (by simpa only [hArgsMem] using hMWords) (by simpa only [hArgsMem] using hRWords)
  refine ⟨gcdAssignments.length+1+ticks,result,?_,hPc,?_,hCap,hWords,hSupport,hRelation,hPtr,hEnd,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hArgsExec,Option.bind_some,hr]
  · exact cache_of_frame _ _ _ _ _ _ _ _ args result hArgsCache (fun i hi=>hIndices i (by omega))
  · rw [←hEnd,hPtr]
    omega
  · intro x hx
    rw [hMem x hx,hArgsMem]
  · intro i hi
    exact (hIndices i (by omega)).trans
      (prepared_index _ _ _ _ _ _ _ (by simp [gcdAssignments,destination];omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers backend power 2 3 gcdAssignments s) i)

  · push_cast
    linarith

end NLABrentKungInverseRepresentativeGcdPrefix
end
