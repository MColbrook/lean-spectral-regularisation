module

/- Attributed source port of CauchyDensePreparationDataWork; original pinned source SHA256 cc35bc28df48d1bdc590887edccad11c903b0c5066fdc34d428a63f0b642a43c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseTransposePrefixWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePolynomialStagesWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseNodeProductStageWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePreparedFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDensePreparationData
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientPolynomialCoefficientArrayView

def preparationProgram (K : ℕ) : Program :=
 sequenceProgram NLAFFTClientCauchyDenseTransposePrefix.prefixProgram
  (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.leftProgram K)
   (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rightProgram K)
    (sequenceProgram (NLAFFTClientCauchyDensePolynomialStages.rhsProgram K)
     (NLAFFTClientCauchyDenseNodeProductStage.QProgram K))))

def preparationClock (K n w r : ℕ) : ℕ :=
 79+NLAOrdinaryRectangularTransposeProgram.transposeClock n w+
 NLAOrdinaryRectangularTransposeProgram.transposeClock n r+
 NLAFFTClientBatchedNodeInterpolationLoop.batchClock K w n+
 NLAFFTClientBatchedNodeWeightedLoop.batchClock K w n+
 NLAFFTClientBatchedNodeInterpolationLoop.batchClock K r n+
 NLAFFTClientCauchyNodeProductExecution.nodeClock K n

structure Prepared (n w r a b U V B output base : ℕ) (original final : MachineState) : Prop where
 cache : Cached n w r a b U V B output base final
 left_rows : ∀ l : Fin w,rowPolynomial final.memory (leftPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.leftPolynomial (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory a i.val)
   (rawMatrix original.memory U n w) l
 right_rows : ∀ l : Fin w,rowPolynomial final.memory (rightPolynomial n w r base) n l.val=
  NLACauchyPolynomialReduction.rightPolynomial (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory b i.val)
   (rawMatrix original.memory V w n) l
 rhs_rows : ∀ j : Fin r,rowPolynomial final.memory (rhsPolynomial n w r base) n j.val=
  NLACauchyPolynomialReduction.rhsPolynomial (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory b i.val)
   (rawMatrix original.memory B n r) j
 Q_words : ∀ i,i<n+1 → NLAPolynomialDegree.readComplex final.memory (nodePolynomial n w r base) i=
  (NLACauchyPolynomialReduction.nodePolynomial (fun j : Fin n=>NLAPolynomialDegree.readComplex original.memory b j.val)).coeff i
 memory : ∀ x,x<base → final.memory x=original.memory x
 indices : ∀ i,51000 ≤ i → final.indices i=original.indices i
 reals : ∀ i,32 ≤ i → final.registers i=original.registers i

end NLAFFTClientCauchyDensePreparationData
end
