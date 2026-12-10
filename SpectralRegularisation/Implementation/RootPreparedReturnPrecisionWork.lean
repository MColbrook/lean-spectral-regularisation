module

public import SpectralRegularisation.Implementation.RootDerivativeReturnOuterPrecisionWork
public import SpectralRegularisation.Implementation.RootRecursiveOutputWork
public import SpectralRegularisation.Implementation.RootBaseEndpointWork
public import SpectralRegularisation.Implementation.RootDerivativePreparationExecutionWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnOuterUpperWork

@[expose] public section

/-! One physical output contract for the intended recursive root program.
The degree0/1 implementation satisfies it here. A separate return bridge
consumes this contract for a genuine derivative child and derives every saved
word and parent coefficient required by the actual return/outer code.
This file does not assert that the whole recursive root program exists.
Attribution: the checked base, preparation, stack return and outer endpoints
are reused. The child contract must ultimately be discharged by recursion. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPreparedReturnPrecision
open NLARootRecursiveOutput
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLARootResidualCover NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootRecursiveFrames NLARootBaseExecution
  NLARootDerivativePreparationExecution NLALargeAnnulusOuterHeadUpper
  NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound
open scoped BigOperators

theorem returnOuter_from_prepared_child_with_precision (radix m b source arena : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (parent prepared child : MachineState)
    (hPrepared : Prepared m b source arena p parent prepared)
    (hChild : RootPost (derivativeDegree m)
      (childExponent m (derivativeDegree m) (dilation m) b)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18)
      (normalizedDerivative p (derivativeOrder m)) prepared child)
    (hpc : child.pc=0) :
    ∃ ticks final,execute (NLARootDerivativeReturnOuter.returnOuterProgram radix) ticks child=some final ∧
      Halted (NLARootDerivativeReturnOuter.returnOuterProgram radix) final ∧
      final.pc=NLARootDerivativeReturnOuter.returnOuterSize radix ∧
      ticks ≤ NLARootDerivativeReturnExecution.returnClock
        (savedWords m b source arena (parent.indices 5) (parent.indices 33000) (precisionB m b)
          (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
          (NLAHighDerivativeSetup.workspaceEnd m arena)
          (childExponent m (derivativeDegree m) (dilation m) b))+
        NLALargeAnnulusOuterExecution.outerClock radix m (precisionB m b) (derivativeDegree m)+2 ∧
      Metadata m (precisionB m b) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) (derivativeDegree m) final ∧
      Success radix m (precisionB m b) source
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) p final ∧
      ParentCache m b source arena (parent.indices 5) (parent.indices 33000) final ∧
      final.indices 33309=precisionB m b ∧
      (∀ x,x < child.indices 20 ∨ memoryEnd radix m (precisionB m b)
        (child.indices 20+4*derivativeDegree m*(derivativeDegree m+1)) ≤ x → final.memory x=child.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=child.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=child.registers i) := by
  obtain ⟨values,hRead,hResidual⟩:=hChild.root_words
  have hTop : child.indices 5=NLAHighDerivativeSetup.workspaceEnd m arena+18 :=
    hChild.stack.trans hPrepared.stack_top
  have hSaved : ∀ i < 16,child.memory (NLAHighDerivativeSetup.workspaceEnd m arena+i)=
      ((savedWords m b source arena (parent.indices 5) (parent.indices 33000) (precisionB m b)
        (derivativeDegree m) (NLAHighDerivativeSetup.outputBase m arena)
        (NLAHighDerivativeSetup.workspaceEnd m arena)
        (childExponent m (derivativeDegree m) (dilation m) b)).getD i 0:ℝ) := by
    intro i hi
    exact (hChild.memory_prefix _ (by omega)).trans (hPrepared.saved_naturals i hi)
  have hEta : child.memory (NLAHighDerivativeSetup.workspaceEnd m arena+16)=
      NLARootRadiusEndpoints.threshold (precisionB m b) :=
    (hChild.memory_prefix _ (by omega)).trans hPrepared.saved_eta
  have hAccuracy : child.memory (NLAHighDerivativeSetup.workspaceEnd m arena+17)=
      derivativeAccuracy m (dilation m) b :=
    (hChild.memory_prefix _ (by omega)).trans hPrepared.saved_accuracy
  have hParentBefore : source+2*(m+1) ≤ NLAHighDerivativeSetup.workspaceEnd m arena+18 := by
    unfold NLAHighDerivativeSetup.workspaceEnd
    omega
  have hFront : source+2*(m+1) ≤ child.indices 20 := by
    have hLower:=hChild.output_lower
    have hFresh:=hChild.fresh
    omega
  have hParentWords : ∀ j < m+1,readComplex child.memory source j=p.coeff j := by
    intro j hj
    exact (readComplex_prefix child.memory prepared.memory source (m+1)
      (NLAHighDerivativeSetup.workspaceEnd m arena+18) hParentBefore hChild.memory_prefix j hj).trans
      (hPrepared.parent_words j hj)
  exact NLARootDerivativeReturnOuterPrecision.returnOuterProgram_correct_with_precision radix m b source arena
    (parent.indices 5) (parent.indices 33000) (child.indices 19) (child.indices 20)
    hRadix hm p hMonic hDegree hUnit values hResidual child hpc hTop hSaved hEta hAccuracy
    hChild.count rfl rfl hRead hChild.fresh hFront hParentWords


end NLARootPreparedReturnPrecision
end
