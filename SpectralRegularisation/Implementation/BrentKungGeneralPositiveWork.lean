module

public import SpectralRegularisation.Implementation.BrentKungGeneralDispatchWork
public import SpectralRegularisation.Implementation.BrentKungGeneralInverseCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralPositive
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralDispatch NLABrentKungTraceFunctional

/-- The positive branch calls the actual inverse/trace kernel. Its local
modulus/flag promises are derived by the raw common-zero prefix in the root. -/
theorem positive_suffix (backend : UniformBackend) (power NW NV NF wbase vbase fbase B e mb CB : ℕ)
    (hPower : 0<power) (he : 0<e)
    (f v M : Polynomial ℂ) (hf : f.degree<(NF : WithBot ℕ)) (hv : v.degree<(NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (hFBefore : fbase+2*NF ≤ CB) (hVBefore : vbase+2*NV ≤ CB) (hMBefore : mb+2*(e+1) ≤ CB)
    (s : MachineState) (hpc : s.pc=address backend power 2)
    (hInput : Inputs NW NV NF wbase vbase fbase B s)
    (hZero : s.indices 19=0) (hE : s.indices 1=e) (hMb : s.indices 16=mb) (hCB : s.indices 17=CB)
    (hFWords : ∀ i<NF,readComplex s.memory fbase i=f.coeff i)
    (hVWords : ∀ i<NV,readComplex s.memory vbase i=v.coeff i)
    (hMWords : ∀ i<e+1,readComplex s.memory mb i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (generalProgram backend power) ticks s=some final ∧
      final.pc=address backend power 8 ∧ final.indices 0=e+1 ∧
      (∀ i<e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      CB ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
      (∀ x,x<CB ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.inverseClock backend power NF NV e+13 := by
  let chosen:=dispatchResult backend power 6 s
  have hChosenRun:=dispatch_positive backend power s hpc hZero (by omega)
  have hChosenInput : Inputs NW NV NF wbase vbase fbase B chosen :=
    inputs_of_frame _ _ _ _ _ _ _ s chosen hInput (fun i hi hu=>
      dispatchResult_indices backend power 6 i s (by omega))
  let args:=prepared backend power 6 7 inverseAssignments chosen
  have hArgsRun:=setup_execution backend power 6 7 inverseAssignments (by decide) rfl chosen rfl
  have hArgsMem : args.memory=s.memory :=
    (prepared_memory _ _ _ _ _ _).trans rfl
  have hArgsInput:=inverse_values backend power NW NV NF wbase vbase fbase B e mb CB chosen hChosenInput
    (by simpa [chosen,dispatchResult] using hE) (by simpa [chosen,dispatchResult] using hMb)
    (by simpa [chosen,dispatchResult] using hCB)
  obtain ⟨roots,hRoots,hNonzero,tc,final,hCallRun,hFinalPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralInverseCall.inverse_trace backend power NF NV e fbase vbase mb CB hPower he
      f v M hf hv hM hDegree hCoprime hFBefore hVBefore hMBefore args rfl hArgsInput
      (by simpa only [hArgsMem] using hFWords) (by simpa only [hArgsMem] using hVWords)
      (by simpa only [hArgsMem] using hMWords)
  refine ⟨roots,hRoots,hNonzero,3+(inverseAssignments.length+1)+tc,final,?_,hFinalPc,hCount,
    hWords,hBase,hSpan,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,hChosenRun,Option.bind_some,hArgsRun,Option.bind_some,hCallRun]
  · intro x hx
    exact (hMemory x hx).trans (congrFun hArgsMem x)
  · intro i hi
    exact (hIndices i (by omega)).trans
      ((prepared_index backend power 6 7 i inverseAssignments chosen (by simp [inverseAssignments,destination];omega)).trans
        (dispatchResult_indices backend power 6 i s (by omega)))
  · intro i hi
    exact (hReals i hi).trans (congrFun (prepared_registers backend power 6 7 inverseAssignments chosen) i)
  · norm_num [inverseAssignments] at hClock ⊢
    linarith

end NLABrentKungGeneralPositive
end
