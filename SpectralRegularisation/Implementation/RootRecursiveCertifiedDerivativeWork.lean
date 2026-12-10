module

public import SpectralRegularisation.Implementation.RootRecursiveCertifiedContractWork
public import SpectralRegularisation.Implementation.RootRecursiveDerivativePathWork

@[expose] public section

/-! Charged derivative bridge for the SAME fixed4/2 code. The actual selected
child time has its TraceTree certificate; preparation and return routing have
separate actual times and bounds. The explicit proof-only child Profile must
be derived by the enclosing global invariant. No whole-clock claim is made.
Attributed reuse: both previously checked derivative-front/path proofs, exact
source hashes recorded by this generator; repeated proof credit is zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveCertifiedDerivative
open NLARootRecursiveCertifiedContract NLARootRecursionTreeBound
  NLARootRecursiveBasePath NLARootRecursiveDerivative
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveContract NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter
  NLARootStableResult NLARootRecursiveOutput NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootDerivativePreparationExecution NLARootRecursiveFrames
  NLALargeAnnulusOuterHeadUpper NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound

theorem derivative_child_and_outer_certified (Profile : CallProfile) (D : ℝ)
    (m bits source arena : ℕ) (hm : 200<m) (ih : ∀ d,d<m → CertifiedSolvesDegree Profile D d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (parent prepared : MachineState) (hpc : prepared.pc=label 4 2 0)
    (P : NLARootDerivativePreparationExecution.Prepared m bits source arena p parent prepared)
    (hProfile : Profile (derivativeDegree m)
      (childExponent m (derivativeDegree m) (dilation m) bits)
      (NLAHighDerivativeSetup.outputBase m arena)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18) 1) :
    ∃ ts tt child tr final,execute fixedProgram (ts+tt) prepared=some child ∧ child.pc=label 4 2 7 ∧
      tt≤6 ∧ TraceTree D (derivativeDegree m) ts ∧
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
  obtain ⟨ts,u,hRunS,hPcS,postS,hTree⟩:=ih (derivativeDegree m) hd
    (childExponent m (derivativeDegree m) (dilation m) bits)
    (NLAHighDerivativeSetup.outputBase m arena) (NLAHighDerivativeSetup.workspaceEnd m arena+18)
    (normalizedDerivative p (derivativeOrder m)) P.monic P.degree P.unit hChildBefore
    prepared hpc P.degree_arg P.request P.source_arg P.arena_arg P.child_words
    (by simpa only [P.stack_top,P.return_phase] using hProfile)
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
  refine ⟨ts,tt,child,tr,final,hAllChild,?_,hRouteClock,hTree,hRunR,hHaltR,hPcR,postChild.count,postChild.output_exact,postChild.frontier_exact,hClockR,hMeta,hSuccess,hCache,hPrecision,?_,?_,?_⟩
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



theorem large_preparation_and_child_certified (Profile : CallProfile) (D : ℝ)
    (m bits source arena : ℕ) (hm : 200<m) (ih : ∀ d,d<m → CertifiedSolvesDegree Profile D d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=label 4 2 6)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i)
    (hProfile : Profile (derivativeDegree m)
      (childExponent m (derivativeDegree m) (dilation m) bits)
      (NLAHighDerivativeSetup.outputBase m arena)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18) 1) :
    ∃ tp ts tt child tr final,execute fixedProgram (tp+1+(ts+tt)) initial=some child ∧ child.pc=label 4 2 7 ∧
      tp≤preparationClock m bits ∧ tt≤6 ∧ TraceTree D (derivativeDegree m) ts ∧
      execute (NLARootDerivativeReturnOuter.returnOuterProgram 4) tr {child with pc:=0}=some final ∧
      Halted (NLARootDerivativeReturnOuter.returnOuterProgram 4) final ∧
      final.pc=NLARootDerivativeReturnOuter.returnOuterSize 4 ∧
      child.indices 18=derivativeDegree m ∧
      child.indices 19=NLAHighDerivativeSetup.workspaceEnd m arena+18 ∧
      child.indices 20=NLAHighDerivativeSetup.workspaceEnd m arena+18+2*derivativeDegree m ∧
      tr ≤ NLARootDerivativeReturnExecution.returnClock
        (savedWords m bits source arena (initial.indices 5) (initial.indices 33000) (precisionB m bits)
          (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
          (NLAHighDerivativeSetup.workspaceEnd m arena)
          (childExponent m (derivativeDegree m) (dilation m) bits))+
        NLALargeAnnulusOuterExecution.outerClock 4 m (precisionB m bits) (derivativeDegree m)+2 ∧
      Metadata m (precisionB m bits) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) (derivativeDegree m) final ∧
      Success 4 m (precisionB m bits) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) p final ∧
      ParentCache m bits source arena (initial.indices 5) (initial.indices 33000) final ∧
      final.indices 33309=precisionB m bits ∧
      (∀ x,x<arena → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tp,raw,hRunP,hHaltP,hPcP,hClockP,P⟩:=
    NLARootDerivativePreparationExecution.preparationProgram_correct
      m bits source arena hm p hp hDegree hUnit hSeparate
      {initial with pc:=0} rfl hM hSource hArena hBits hWords
  let prepared : MachineState:={raw with pc:=label 4 2 0}
  have P' : NLARootDerivativePreparationExecution.Prepared m bits source arena p initial prepared := by
    have h:=prepared_pc_transfer P initial.pc (label 4 2 0)
    have hInput : ({initial with pc:=0}:MachineState).pc=0 := rfl
    have hState : {({initial with pc:=0}:MachineState) with pc:=initial.pc}=initial := by rfl
    simpa only [hState] using h
  have hPlace : execute fixedProgram (tp+1) initial=some prepared :=
    placed_kernel_execute 4 2 6 0 tp NLARootDerivativePreparationProgram.preparationProgram
      (by rw [parts_length];decide) (by rfl) initial raw hpc hRunP hHaltP
  obtain ⟨ts,tt,child,tr,final,hChild,hChildPc,hRouterClock,hTree,hReturn,hReturnHalt,hReturnPc,hChildCount,hChildSource,hChildFront,hReturnClock,hMeta,hSuccess,
    hCache,hPrecision,hMem,hIndex,hReal⟩:=
      derivative_child_and_outer_certified Profile D m bits source arena hm ih p hp hDegree hUnit hSeparate
        initial prepared rfl P' hProfile
  have hAll : execute fixedProgram (tp+1+(ts+tt)) initial=some child := by
    rw [execute_add,hPlace,Option.bind_some];exact hChild
  exact ⟨tp,ts,tt,child,tr,final,hAll,hChildPc,hClockP,hRouterClock,hTree,hReturn,hReturnHalt,hReturnPc,hChildCount,hChildSource,hChildFront,hReturnClock,hMeta,hSuccess,
    hCache,hPrecision,hMem,hIndex,hReal⟩

end NLARootRecursiveCertifiedDerivative
end
