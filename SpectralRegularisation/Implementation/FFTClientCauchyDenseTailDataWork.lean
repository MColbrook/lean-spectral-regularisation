module

/- Attributed source port of CauchyDenseTailDataWork; original pinned source SHA256 736688b78dd9936c849917b3fdf124ec7ebf8a0c58fe5184e0af0f7866d064cc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseRemainderSemanticWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDensePreparedTransferWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseValueStagesWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseOutputStagesWork
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseReturnStageWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseTailData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLACauchyDenseLayout NLAFFTClientCauchyDenseProgram NLAFFTClientCauchyDensePreparationData NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientCauchyDenseRemainderSemantic
variable {q R : ℕ}

def tailProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
 sequenceProgram (NLAFFTClientCauchyDenseRemainderStage.coreProgram K scheme)
  (sequenceProgram NLAFFTClientCauchyDenseRemainderCopy.downProgram
   (sequenceProgram (NLAFFTClientCauchyDenseValueStages.evaluationProgram K)
    (sequenceProgram (NLAFFTClientCauchyDenseValueStages.denominatorProgram K)
     (sequenceProgram NLAFFTClientCauchyDenseOutputStages.quotientProgram
      (sequenceProgram NLAFFTClientCauchyDenseOutputStages.outputProgram
       (program NLAFFTClientCauchyDenseProgram.returnAssignments))))))

def tailClock (K q R n w r base : ℕ) : ℕ :=
 let L:=remainderLayout n w r base
 let S:=NLAFFTClientBatchedGeneralQRemainderData.count L
 60+NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R L+12*r*S+
 NLAFFTClientBatchedNodeEvaluationBatchLoop.batchClock K r S n+
 NLAFFTClientBatchedNodeEvaluationExecution.rowClock K (n+1) n+
 NLACauchyQuotientBatchClock.batchClock r n+
 NLAOrdinaryRectangularTransposeProgram.transposeClock r n

def wholeProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
 sequenceProgram (preparationProgram K) (tailProgram K scheme)

def wholeClock (K q R n w r base : ℕ) : ℕ :=
 preparationClock K n w r+1+tailClock K q R n w r base

def valuePolynomial (n w r a b U V B : ℕ) (original : MachineState) (j : Fin r) : Polynomial ℂ :=
 NLACauchyPolynomialReduction.modularSum
  (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory a i.val)
  (fun i : Fin n=>NLAPolynomialDegree.readComplex original.memory b i.val)
  (rawMatrix original.memory U n w) (rawMatrix original.memory V w n) (rawMatrix original.memory B n r) j

def value (n w r a b U V B : ℕ) (original : MachineState) (i : Fin n) (j : Fin r) : ℂ :=
 (valuePolynomial n w r a b U V B original j).eval (NLAPolynomialDegree.readComplex original.memory a i.val)/
 (modulus n b original).eval (NLAPolynomialDegree.readComplex original.memory a i.val)

structure Post (n w r a b U V B output base : ℕ) (original final : MachineState) : Prop where
 count : final.indices 0=n
 width : final.indices 1=r
 outputBase : final.indices 15=output
 outputEnd : final.indices 16=output+2*(n*r)
 scratchStart : final.indices 17=stageArena n w r base
 words : ∀ i : Fin n,∀ j : Fin r,NLAPolynomialDegree.readComplex final.memory output (i.val*r+j.val)=
  value n w r a b U V B original i j
 memory : ∀ x,x<base → (x<output ∨ output+2*(n*r) ≤ x) → final.memory x=original.memory x
 indices : ∀ i,51000 ≤ i → final.indices i=original.indices i
 reals : ∀ i,32 ≤ i → final.registers i=original.registers i

end NLAFFTClientCauchyDenseTailData
end
