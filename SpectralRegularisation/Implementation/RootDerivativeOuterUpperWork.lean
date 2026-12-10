module

public import SpectralRegularisation.Implementation.RootDerivativeOuterWork
public import SpectralRegularisation.Implementation.LargeAnnulusOuterExecutionUpperWork
public import SpectralRegularisation.Implementation.RootDerivativeCandidatesWork

@[expose] public section

/-! Discharge the outer controller's derivative-approximation and radius-two
candidate promises from the genuine recursive child's coefficient residual.
The actual child execution, saving its parent frame and returning these words
remain obligations of the enclosing recursive program. No future outer trace,
chosen derivative root, matched label or successful query is supplied. -/
/-! Additive upper-memory strengthening of RootDerivativeOuterWork.
The exact existing program and old proof material receive zero repeated
credit. Original source SHA256 c260e283c279bd122ff3d838eef4cbef394640bc3ee5918b83cd04b68902b656. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeOuterUpper
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLARootSplitNumerics NLARootPrecisionProgram
  NLARootPrecisionDomain NLAHighDerivativeDomain NLARootResidualCover
  NLARootDerivativeCandidates NLALargeAnnulusOuterProgram
  NLALargeAnnulusOuterInitialization NLALargeAnnulusOuterRound NLALargeAnnulusOuterExecution
open NLALargeAnnulusOuterHeadUpper
open scoped BigOperators Classical

theorem outer_from_child_coefficient_error (radix m b polySource queryArena source frontier : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : Fin (derivativeDegree m) → ℂ)
    (hResidual : coefficientNorm ((∏ i,(X-C (values i)))-
      normalizedDerivative p (derivativeOrder m)) ≤
      (1/2:ℝ)^childExponent m (derivativeDegree m) (dilation m) b)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hPoly : initial.indices 15=polySource) (hQuery : initial.indices 17=queryArena)
    (hB : initial.indices 197=precisionB m b) (hN : initial.indices 18=derivativeDegree m)
    (hSource : initial.indices 19=source) (hFront : initial.indices 20=frontier)
    (hRead : ReadsComplex initial.memory source ((List.finRange (derivativeDegree m)).map values))
    (hFresh : source+2*derivativeDegree m ≤ frontier) (hPolyBefore : polySource+2*(m+1) ≤ frontier)
    (hQuerySpace : frontier+4*derivativeDegree m*budget (derivativeDegree m) ≤ queryArena)
    (hWords : ∀ j < m+1,readComplex initial.memory polySource j=p.coeff j)
    (hA : initial.registers 6001=derivativeAccuracy m (dilation m) b) :
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      ticks ≤ outerClock radix m (precisionB m b) (derivativeDegree m) ∧
      Halted (outerProgram radix) final ∧ final.pc=NLALargeAnnulusOuterProgram.address radix 13 ∧
      Metadata m (precisionB m b) polySource queryArena (derivativeDegree m) final ∧
      Success radix m (precisionB m b) polySource queryArena p final ∧
      (∀ x,x < frontier ∨ memoryEnd radix m (precisionB m b) queryArena ≤ x → final.memory x=initial.memory x) ∧
      (∀ j,31000 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,4800 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨hNorm,hApprox⟩:=candidates_of_coefficient_error m b hm p hMonic hDegree hUnit values hResidual
  have hNormList : ∀ i ∈ List.finRange (derivativeDegree m),‖values i‖ ≤ 2 := by
    intro i _;exact hNorm i
  have hApproxList : ∀ z : ℂ,((derivative)^[derivativeOrder m] p).IsRoot z →
      ∃ i ∈ List.finRange (derivativeDegree m),‖values i-z‖ ≤
        NLARootRadiusEndpoints.threshold (precisionB m b)/(100*((m+3:ℕ):ℝ)) := by
    intro z hz
    obtain ⟨i,hi⟩:=hApprox z hz
    refine ⟨i,by simp,?_⟩
    simpa only [derivativeAccuracy,dilation] using hi
  have hCount : initial.indices 18=(List.finRange (derivativeDegree m)).length := by
    simpa only [List.length_finRange] using hN
  have hA0 : initial.registers 6001=
      NLARootRadiusEndpoints.threshold (precisionB m b)/(100*((m+3:ℕ):ℝ)) := by
    simpa only [derivativeAccuracy,dilation] using hA
  have result:=NLALargeAnnulusOuterExecutionUpper.outerProgram_correct radix m (precisionB m b) polySource queryArena source frontier
    hRadix hm p hMonic hDegree hUnit values (List.finRange (derivativeDegree m)) hNormList hApproxList
    initial hpc hM hPoly hQuery hB hCount hSource hFront hRead
    (by simpa only [List.length_finRange] using hFresh) hPolyBefore
    (by simpa only [List.length_finRange] using hQuerySpace) hWords hA0
  simpa only [List.length_finRange] using result

end NLARootDerivativeOuterUpper
end
