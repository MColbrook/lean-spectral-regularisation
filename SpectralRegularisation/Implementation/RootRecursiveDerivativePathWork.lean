module

public import SpectralRegularisation.Implementation.RootRecursiveDerivativeFrontWork
public import SpectralRegularisation.Implementation.RootRecursiveBasePathWork

@[expose] public section

/-! Actual placed derivative-preparation and recursive-child path, starting at the large
branch of the fixed program. The verified smaller-degree solver is a local induction
hypothesis, discharged by the eventual strong induction. The resulting outer endpoint has
genuine Success/Metadata/ParentCache, ready for the charged handoff and factor stages. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveDerivativePath
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootRecursiveContract NLARootRecursiveCoreProgram NLARootRecursiveBasePath
  NLARootRecursiveDerivative NLARootRecursiveDerivativeFront NLARootSplitNumerics NLARootPrecisionProgram
  NLARootDerivativePreparationExecution NLARootRecursiveFrames
  NLALargeAnnulusOuterHeadUpper NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound

theorem large_preparation_and_child
    (m bits source arena : ℕ) (hm : 200<m) (ih : ∀ d,d<m → SolvesDegree d)
    (p : ℂ[X]) (hp : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=label 4 2 6)
    (hM : initial.indices 0=m) (hBits : initial.indices 4500=bits)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ tc child tr final,execute fixedProgram tc initial=some child ∧ child.pc=label 4 2 7 ∧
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
  obtain ⟨tc,child,tr,final,hChild,hChildPc,hReturn,hReturnHalt,hReturnPc,hChildCount,hChildSource,hChildFront,hReturnClock,hMeta,hSuccess,
    hCache,hPrecision,hMem,hIndex,hReal⟩:=
      derivative_child_and_outer_with_frontier m bits source arena hm ih p hp hDegree hUnit hSeparate
        initial prepared rfl P'
  have hAll : execute fixedProgram (tp+1+tc) initial=some child := by
    rw [execute_add,hPlace,Option.bind_some];exact hChild
  exact ⟨tp+1+tc,child,tr,final,hAll,hChildPc,hReturn,hReturnHalt,hReturnPc,hChildCount,hChildSource,hChildFront,hReturnClock,hMeta,hSuccess,
    hCache,hPrecision,hMem,hIndex,hReal⟩

end NLARootRecursiveDerivativePath
end
