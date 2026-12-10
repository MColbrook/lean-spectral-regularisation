module

public import SpectralRegularisation.Implementation.RootRecursiveDerivativeWork

@[expose] public section

/-! SAME-code/proof derivative bridge retains previously constructed exact
child frontier and concrete return clock for subsequent whole-controller
composition. Original ROOT source 9ea7463a6a5dbd995ddce0143725678da4656e5b92e013fb539afd3b54de6ab4; repeated proof credit zero.
This source has not been submitted to Lean while transport credits are blocked. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveDerivativeFront
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveContract NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter
  NLARootStableResult NLARootRecursiveOutput NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootDerivativePreparationExecution NLARootRecursiveFrames
  NLALargeAnnulusOuterHeadUpper NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound

theorem derivative_child_and_outer_with_frontier
    (m bits source arena : ℕ) (hm : 200<m) (ih : ∀ d,d<m → SolvesDegree d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (parent prepared : MachineState) (hpc : prepared.pc=label 4 2 0)
    (P : NLARootDerivativePreparationExecution.Prepared m bits source arena p parent prepared) :
    ∃ tc child tr final,execute fixedProgram tc prepared=some child ∧ child.pc=label 4 2 7 ∧
      execute (NLARootDerivativeReturnOuter.returnOuterProgram 4) tr {child with pc:=0}=some final ∧
      Halted (NLARootDerivativeReturnOuter.returnOuterProgram 4) final ∧
      final.pc=NLARootDerivativeReturnOuter.returnOuterSize 4 ∧
      child.indices 18=derivativeDegree m ∧
      child.indices 19=NLAHighDerivativeSetup.workspaceEnd m arena+18 ∧
      child.indices 20=NLAHighDerivativeSetup.workspaceEnd m arena+18+2*derivativeDegree m ∧
      tr ≤ NLARootDerivativeReturnExecution.returnClock
        (savedWords m bits source arena (parent.indices 5) (parent.indices 33000) (precisionB m bits)
          (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
          (NLAHighDerivativeSetup.workspaceEnd m arena)
          (childExponent m (derivativeDegree m) (dilation m) bits))+
        NLALargeAnnulusOuterExecution.outerClock 4 m (precisionB m bits) (derivativeDegree m)+2 ∧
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
  refine ⟨ts+tt,child,tr,final,hAllChild,?_,hRunR,hHaltR,hPcR,postChild.count,postChild.output_exact,postChild.frontier_exact,hClockR,hMeta,hSuccess,hCache,hPrecision,?_,?_,?_⟩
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


end NLARootRecursiveDerivativeFront
end
