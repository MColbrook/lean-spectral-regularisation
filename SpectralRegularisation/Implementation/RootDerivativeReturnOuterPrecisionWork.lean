module

public import SpectralRegularisation.Implementation.RootDerivativeReturnPrecisionWork
public import SpectralRegularisation.Implementation.RootDerivativeOuterUpperWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnOuterWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterExecutionUpperWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnExecutionWork
public import SpectralRegularisation.Implementation.RootDerivativeOuterWork
public import SpectralRegularisation.Implementation.HighDerivativeSetupWork

@[expose] public section

/-! SAME-code metadata strengthening; original source 445867755a0cf7fdb17b5941b066f01aeb530f636caf7d3b34dd55433e0b43f2. Attributed ROOT proof reuse has zero repeated credit. -/
/-! Actual composition of the derivative return and the complete outer
controller. A child's genuine coefficient-error postcondition is the explicit
entry condition at this intermediate return point. The child execution is
not asserted here. The query-arena gap is computed, never cleared or supplied
as a guessed future-workspace bound. -/
/-! Additive upper-memory strengthening of RootDerivativeReturnOuterWork.
The exact existing program and old proof material receive zero repeated
credit. Original source SHA256 04910c999e4a4f2815ba9cb17adc12339d88bea67c0d4f6c75ca2e8857f4a9bc. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeReturnOuterPrecision
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLARootRecursiveFrames NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootResidualCover NLAComplexProjectionMemory NLAUniformMatrixScheduler
  NLARootDerivativeReturnProgram NLARootDerivativeReturnExecution
  NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterRound NLALargeAnnulusOuterExecution
open scoped BigOperators

open NLARootDerivativeReturnOuter NLALargeAnnulusOuterHeadUpper

theorem returnOuterProgram_correct_with_precision
    (radix m b source arena top phase roots frontier : ℕ) (hRadix : 2 ≤ radix) (hm : 200 < m)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : Fin (derivativeDegree m)→ℂ)
    (hResidual : coefficientNorm ((∏ i,(X-C (values i)))-
      normalizedDerivative p (derivativeOrder m)) ≤
      (1/2:ℝ)^childExponent m (derivativeDegree m) (dilation m) b)
    (initial : MachineState) (hpc : initial.pc=0)
    (hTop : initial.indices 5=NLAHighDerivativeSetup.workspaceEnd m arena+18)
    (hWords : ∀ i < 16,initial.memory (NLAHighDerivativeSetup.workspaceEnd m arena+i)=
      ((savedWords m b source arena top phase (precisionB m b) (derivativeDegree m)
        (NLAHighDerivativeSetup.outputBase m arena) (NLAHighDerivativeSetup.workspaceEnd m arena)
        (childExponent m (derivativeDegree m) (dilation m) b)).getD i 0:ℝ))
    (hEta : initial.memory (NLAHighDerivativeSetup.workspaceEnd m arena+16)=
      NLARootRadiusEndpoints.threshold (precisionB m b))
    (hAccuracy : initial.memory (NLAHighDerivativeSetup.workspaceEnd m arena+17)=
      derivativeAccuracy m (dilation m) b)
    (hCount : initial.indices 18=derivativeDegree m) (hRoots : initial.indices 19=roots)
    (hFront : initial.indices 20=frontier)
    (hRead : ReadsComplex initial.memory roots ((List.finRange (derivativeDegree m)).map values))
    (hFresh : roots+2*derivativeDegree m ≤ frontier) (hBefore : source+2*(m+1) ≤ frontier)
    (hParentWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (returnOuterProgram radix) ticks initial=some final ∧
      Halted (returnOuterProgram radix) final ∧ final.pc=returnOuterSize radix ∧
      ticks ≤ returnClock (savedWords m b source arena top phase (precisionB m b) (derivativeDegree m)
          (NLAHighDerivativeSetup.outputBase m arena) (NLAHighDerivativeSetup.workspaceEnd m arena)
          (childExponent m (derivativeDegree m) (dilation m) b))+
        outerClock radix m (precisionB m b) (derivativeDegree m)+2 ∧
      Metadata m (precisionB m b) source (frontier+4*derivativeDegree m*(derivativeDegree m+1))
        (derivativeDegree m) final ∧
      Success radix m (precisionB m b) source (frontier+4*derivativeDegree m*(derivativeDegree m+1)) p final ∧
      ParentCache m b source arena top phase final ∧
      final.indices 33309=precisionB m b ∧
      (∀ x,x < frontier ∨ memoryEnd radix m (precisionB m b)
        (frontier+4*derivativeDegree m*(derivativeDegree m+1)) ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tr,returned,hReturn,hReturnHalt,hReturnPc,hReturnClock,hPrecision,hRestored⟩:=
    NLARootDerivativeReturnPrecision.returnProgram_correct_with_precision m b source arena top phase (precisionB m b) (derivativeDegree m)
      (NLAHighDerivativeSetup.outputBase m arena) (NLAHighDerivativeSetup.workspaceEnd m arena)
      (childExponent m (derivativeDegree m) (dilation m) b)
      (NLAHighDerivativeSetup.workspaceEnd m arena) roots frontier
      (NLARootRadiusEndpoints.threshold (precisionB m b)) (derivativeAccuracy m (dilation m) b)
      initial hpc hTop hWords hEta hAccuracy hCount hRoots hFront
  have hReadRestored : ReadsComplex returned.memory roots ((List.finRange (derivativeDegree m)).map values) := by
    rw [hRestored.memory_frame];exact hRead
  have hParentRestored : ∀ j < m+1,readComplex returned.memory source j=p.coeff j := by
    rw [hRestored.memory_frame];exact hParentWords
  have hSpace : frontier+4*derivativeDegree m*budget (derivativeDegree m) ≤
      frontier+4*derivativeDegree m*(derivativeDegree m+1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (budget_le_count_add_one (derivativeDegree m))) _
  obtain ⟨outerTicks,outer,hOuter,hOuterClock,hOuterHalt,hOuterPc,hMetadata,hSuccess,hMemory,hIndex,hReal⟩:=
    NLARootDerivativeOuterUpper.outer_from_child_coefficient_error radix m b source
      (frontier+4*derivativeDegree m*(derivativeDegree m+1)) roots frontier hRadix hm
      p hMonic hDegree hUnit values hResidual {returned with pc:=0} rfl
      hRestored.degree_arg hRestored.source_arg hRestored.query_arena hRestored.precision_arg
      hRestored.candidate_count hRestored.candidate_source hRestored.frontier_word
      hReadRestored hFresh hBefore hSpace hParentRestored hRestored.accuracy_word
  let ticks := tr+1+(outerTicks+1+0)
  have hReturnReset : execute returnProgram tr {initial with pc:=0}=some returned := by
    have hi : {initial with pc:=0}=initial := by rw [←hpc]
    rw [hi];exact hReturn
  have hTrace : ChainExecution (returnOuterSources radix) initial ticks outer := by
    exact ChainExecution.cons _ _ _ _ _ _ _ hReturnReset hReturnHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hOuter hOuterHalt (ChainExecution.nil outer))
  let final : MachineState := {outer with pc:=returnOuterSize radix}
  have hAll : execute (returnOuterProgram radix) ticks initial=some final := by
    have he:=chainExecution_compile hTrace [] [.halt] (returnOuterSize radix)
    have hi : {initial with pc:=0}=initial := by rw [←hpc]
    simpa [returnOuterProgram,returnOuterSources,hi] using he
  have hParent : ParentCache m b source arena top phase outer := by
    apply parent_cache_transfer _ _ _ _ _ _ returned outer hRestored.parent_cache
    intro i hi
    apply hIndex
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  refine ⟨ticks,final,hAll,returnOuter_halted radix final rfl,rfl,?_,hMetadata,
    NLALargeAnnulusOuterCaller.success_pc_transfer (returnOuterSize radix) outer hSuccess,hParent,?_,?_,?_,?_⟩
  · dsimp [ticks];omega
  · exact (hIndex 33309 (by decide)).trans hPrecision
  · intro x hx
    exact (hMemory x hx).trans (congrFun hRestored.memory_frame x)
  · intro i hi
    exact (hIndex i (by omega)).trans (hRestored.index_frame i hi)
  · intro i hi
    exact (hReal i (by omega)).trans (hRestored.real_frame i hi)


end NLARootDerivativeReturnOuterPrecision
end
