module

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
namespace NLARootRecursiveOutput
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLARootResidualCover NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootRecursiveFrames NLARootBaseExecution
  NLARootDerivativePreparationExecution NLALargeAnnulusOuterHeadUpper
  NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound
open scoped BigOperators

structure RootPost (m b arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop where
  count : final.indices 18=m
  output_lower : arena ≤ final.indices 19
  fresh : final.indices 19+2*m ≤ final.indices 20
  root_words : ∃ values : Fin m→ℂ,
    ReadsComplex final.memory (final.indices 19) ((List.finRange m).map values) ∧
    coefficientNorm ((∏ i,(X-C (values i)))-p) ≤ (1/2:ℝ)^b
  stack : final.indices 5=initial.indices 5
  memory_prefix : ∀ x,x < arena → final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem RootPost.pc_transfer {m b arena : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (pc : ℕ) (h : RootPost m b arena p initial final) :
    RootPost m b arena p initial {final with pc:=pc} := by
  exact ⟨h.count,h.output_lower,h.fresh,h.root_words,h.stack,h.memory_prefix,h.index_frame,h.real_frame⟩

theorem baseProgram_rootPost (m b source arena : ℕ) (hm : m ≤ 1) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute baseProgram ticks initial=some final ∧ Halted baseProgram final ∧
      ticks ≤ 17 ∧ final.pc=17 ∧ RootPost m b arena p initial final := by
  obtain ⟨ticks,final,hRun,hHalt,hClock,hPc,hCount,hOutput,hFront,hRead,hLength,hExact,
    hMemory,hStack,hIndex,hReal⟩:=NLARootBaseEndpoint.baseProgram_correct m source arena hm p
      hMonic hDegree initial hpc hM hSource hArena hWords
  let values : Fin m→ℂ:=fun _=>-p.coeff 0
  have hCases : m=0 ∨ m=1 := by omega
  have hList : (List.finRange m).map values=outputRoots m p := by
    rcases hCases with h0|h1
    · simp [h0,values,outputRoots]
    · simp [h1,values,outputRoots]
  have hProduct : (∏ i,(X-C (values i)))=p := by
    rcases hCases with h0|h1
    · simpa [h0,values,outputRoots] using hExact.symm
    · simpa [h1,values,outputRoots] using hExact.symm
  refine ⟨ticks,final,hRun,hHalt,hClock,hPc,?_⟩
  refine ⟨hCount,?_,?_,?_,hStack,?_,?_,?_⟩
  · simpa only [hOutput] using Nat.le_refl arena
  · simpa only [hOutput,hFront] using Nat.le_refl (arena+2*m)
  · refine ⟨values,?_,?_⟩
    · rw [hOutput,hList];exact hRead
    · rw [hProduct,sub_self]
      simpa [coefficientNorm] using (show (0:ℝ) ≤ (1/2:ℝ)^b by positivity)
  · intro x hx;exact hMemory x (Or.inl hx)
  · intro i hi;exact hIndex i (by omega)
  · intro i hi;exact hReal i (by omega)

theorem returnOuter_from_prepared_child (radix m b source arena : ℕ)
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
  exact NLARootDerivativeReturnOuterUpper.returnOuterProgram_correct radix m b source arena
    (parent.indices 5) (parent.indices 33000) (child.indices 19) (child.indices 20)
    hRadix hm p hMonic hDegree hUnit values hResidual child hpc hTop hSaved hEta hAccuracy
    hChild.count rfl rfl hRead hChild.fresh hFront hParentWords

end NLARootRecursiveOutput
end
