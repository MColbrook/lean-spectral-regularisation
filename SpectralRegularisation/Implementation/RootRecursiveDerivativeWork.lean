module

public import SpectralRegularisation.Implementation.RootRecursiveContractWork
public import SpectralRegularisation.Implementation.RootPreparedReturnPrecisionWork
public import SpectralRegularisation.Implementation.RootDerivativePreparationExecutionWork

@[expose] public section

/-! Actual derivative child of the fixed root program, followed by the checked
ordinary return/outer execution. The local degree-induction hypothesis is
instantiated from the Prepared post of actual preprocessing; no child trace or
coefficient approximation is supplied as a runtime input. Whole-controller
placement and the final strong induction are separate composition obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveDerivative
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveContract NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter
  NLARootStableResult NLARootRecursiveOutput NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootDerivativePreparationExecution NLARootRecursiveFrames
  NLALargeAnnulusOuterHeadUpper NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound

theorem prepared_pc_transfer {m b source arena : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (P : NLARootDerivativePreparationExecution.Prepared m b source arena p initial final) (inputPC outputPC : ℕ) :
    NLARootDerivativePreparationExecution.Prepared m b source arena p {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨P.degree_arg,P.source_arg,P.arena_arg,P.stack_top,P.request,P.return_phase,P.fresh_child,
    P.monic,P.degree,P.unit,P.child_words,P.parent_words,P.saved_naturals,P.saved_eta,P.saved_accuracy,
    P.memory_frame,P.index_frame,P.real_frame⟩

theorem derivative_child_and_outer
    (m bits source arena : ℕ) (hm : 200<m) (ih : ∀ d,d<m → SolvesDegree d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (parent prepared : MachineState) (hpc : prepared.pc=label 4 2 0)
    (P : NLARootDerivativePreparationExecution.Prepared m bits source arena p parent prepared) :
    ∃ tc child tr final,execute fixedProgram tc prepared=some child ∧ child.pc=label 4 2 7 ∧
      execute (NLARootDerivativeReturnOuter.returnOuterProgram 4) tr {child with pc:=0}=some final ∧
      Halted (NLARootDerivativeReturnOuter.returnOuterProgram 4) final ∧
      final.pc=NLARootDerivativeReturnOuter.returnOuterSize 4 ∧
      Metadata m (precisionB m bits) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) (derivativeDegree m) final ∧
      Success 4 m (precisionB m bits) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) p final ∧
      ParentCache m bits source arena (parent.indices 5) (parent.indices 33000) final ∧
      final.indices 33309=precisionB m bits ∧
      (∀ x,x<arena → final.memory x=parent.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=parent.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=parent.registers i) := by
  have hd : derivativeDegree m<m := by have h:=derivative_degree_bounds m hm;omega
  have hChildBefore : NLAHighDerivativeSetup.outputBase m arena+2*(derivativeDegree m+1) ≤
      NLAHighDerivativeSetup.workspaceEnd m arena+18 := by
    rw [←P.arena_arg];exact P.fresh_child
  obtain ⟨ts,u,hRunS,hPcS,postS⟩:=ih (derivativeDegree m) hd
    (childExponent m (derivativeDegree m) (dilation m) bits)
    (NLAHighDerivativeSetup.outputBase m arena) (NLAHighDerivativeSetup.workspaceEnd m arena+18)
    (normalizedDerivative p (derivativeOrder m)) P.monic P.degree P.unit hChildBefore
    prepared hpc P.degree_arg P.request P.source_arg P.arena_arg P.child_words
  obtain ⟨tt,child,hRoute,hRouteClock,hChildPc,postChild,hRouteMemory,hRouteReals,hRouteIndices⟩:=
    route_child postS hPcS 1 (by decide) P.return_phase
  have hAllChild : execute fixedProgram (ts+tt) prepared=some child := by
    rw [execute_add,hRunS,Option.bind_some];exact hRoute
  have hRequested : RootPost (derivativeDegree m)
      (childExponent m (derivativeDegree m) (dilation m) bits)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18)
      (normalizedDerivative p (derivativeOrder m)) prepared {child with pc:=0} :=
    postChild.requested.pc_transfer 0
  obtain ⟨tr,final,hRunR,hHaltR,hPcR,hClockR,hMeta,hSuccess,hCache,hPrecision,hMem,hIndex,hReal⟩:=
    NLARootPreparedReturnPrecision.returnOuter_from_prepared_child_with_precision
      4 m bits source arena (by decide) hm p hp hDegree hUnit hSeparate
      parent prepared {child with pc:=0} P hRequested rfl
  have hWork : arena≤NLAHighDerivativeSetup.workspaceEnd m arena+18 := by
    unfold NLAHighDerivativeSetup.workspaceEnd
    omega
  have hChildFront : arena≤child.indices 20 := by
    have h:=postChild.fresh
    have h2:=postChild.output_lower
    omega
  refine ⟨ts+tt,child,tr,final,hAllChild,?_,hRunR,hHaltR,hPcR,hMeta,hSuccess,hCache,hPrecision,?_,?_,?_⟩
  · simpa [returnStage] using hChildPc
  · intro x hx
    have hxFront : x<({child with pc:=0}:MachineState).indices 20 := by
      change x<child.indices 20
      omega
    exact (hMem x (Or.inl hxFront)).trans
      ((postChild.memory_prefix x (by omega)).trans (P.memory_frame x (Or.inl hx)))
  · intro i hi
    exact (hIndex i hi).trans ((postChild.index_frame i hi).trans (P.index_frame i hi))
  · intro i hi
    exact (hReal i hi).trans ((postChild.real_frame i hi).trans (P.real_frame i hi))

end NLARootRecursiveDerivative
end
