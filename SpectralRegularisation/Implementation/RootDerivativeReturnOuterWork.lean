module

public import SpectralRegularisation.Implementation.RootDerivativeReturnExecutionWork
public import SpectralRegularisation.Implementation.RootDerivativeOuterWork
public import SpectralRegularisation.Implementation.HighDerivativeSetupWork

@[expose] public section

/-! Actual composition of the derivative return and the complete outer
controller. A child's genuine coefficient-error postcondition is the explicit
entry condition at this intermediate return point. The child execution is
not asserted here. The query-arena gap is computed, never cleared or supplied
as a guessed future-workspace bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeReturnOuter
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLARootRecursiveFrames NLARootSplitNumerics
  NLARootPrecisionProgram NLARootPrecisionDomain NLAHighDerivativeDomain
  NLARootResidualCover NLAComplexProjectionMemory NLAUniformMatrixScheduler
  NLARootDerivativeReturnProgram NLARootDerivativeReturnExecution
  NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterRound NLALargeAnnulusOuterExecution
open scoped BigOperators

def returnOuterSources (radix : ℕ) : List Program := [returnProgram,outerProgram radix]

def returnOuterSize (radix : ℕ) : ℕ := 382+(outerProgram radix).length

def returnOuterProgram (radix : ℕ) : Program :=
  chainCode (returnOuterSources radix) 0 (returnOuterSize radix)++[.halt]

theorem budget_le_count_add_one (n : ℕ) : budget n ≤ n+1 := by
  have hp : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hPositive : 0 < (2:ℕ)^n := pow_pos (by decide) n
      rw [pow_succ]
      omega
  exact Nat.add_le_add_right (NLANaturalCeilLog.clog_le_of_le_power n n hp) 1

theorem returnOuter_source_size (radix : ℕ) :
    ((returnOuterSources radix).map List.length).sum=returnOuterSize radix := by
  simp [returnOuterSources,returnOuterSize,return_length]

theorem returnOuter_length (radix : ℕ) :
    (returnOuterProgram radix).length=returnOuterSize radix+1 := by
  simp only [returnOuterProgram,List.length_append,chainCode_length,returnOuter_source_size]
  rfl

theorem returnOuter_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=returnOuterSize radix) :
    Halted (returnOuterProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (returnOuterSources radix) 0 (returnOuterSize radix)) [] .halt
  rw [chainCode_length,returnOuter_source_size] at h
  simpa only [Halted,returnOuterProgram,hpc] using h

theorem returnOuterProgram_correct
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
      (∀ x,x < frontier → final.memory x=initial.memory x) ∧
      (∀ i,40000 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tr,returned,hReturn,hReturnHalt,hReturnPc,hReturnClock,hRestored⟩:=
    returnProgram_correct m b source arena top phase (precisionB m b) (derivativeDegree m)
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
    NLARootDerivativeOuter.outer_from_child_coefficient_error radix m b source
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
    NLALargeAnnulusOuterCaller.success_pc_transfer (returnOuterSize radix) outer hSuccess,hParent,?_,?_,?_⟩
  · dsimp [ticks];omega
  · intro x hx
    exact (hMemory x hx).trans (congrFun hRestored.memory_frame x)
  · intro i hi
    exact (hIndex i (by omega)).trans (hRestored.index_frame i hi)
  · intro i hi
    exact (hReal i (by omega)).trans (hRestored.real_frame i hi)

end NLARootDerivativeReturnOuter
end
