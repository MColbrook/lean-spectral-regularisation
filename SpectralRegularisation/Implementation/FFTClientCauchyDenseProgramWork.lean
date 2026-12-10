module

/- Attributed source port of CauchyDenseProgramWork; original pinned source SHA256 bba55ab37ee173b293a5bb396a0b20b317a92ef53ba2166b88a60f5c036970f9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseArgumentsWork
public import SpectralRegularisation.Implementation.CauchyDenseStageExecutionWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeWeightedCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchCallerWork
public import SpectralRegularisation.Implementation.FFTClientCauchyNodeProductCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderCallerWork
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyDenseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments NLACauchyDenseStageExecution

variable {q R : ℕ}

def remainderLayout (n w r base : ℕ) : NLAFFTClientBatchedGeneralQQuotientData.Layout :=
 { n:=n,width:=w,rhs:=r,qsource:=nodePolynomial n w r base,
   usource:=leftPolynomial n w r base,vsource:=rightPolynomial n w r base,
   wsource:=rhsPolynomial n w r base,base:=stageArena n w r base }

def returnAssignments : List Assignment :=
 [.add 0 50000 50999,.add 1 50002 50999,.add 15 50008 50999,
  .mul 16 50000 50002,.mul 16 16 50998,.add 16 50008 16,.add 17 50030 50999]

def stages (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
 [program setupAssignments,
  configuredProgram uTransposeArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  configuredProgram bTransposeArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  configuredProgram leftArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K),
  configuredProgram rightArguments (NLAFFTClientBatchedNodeWeightedProgram.batchProgram K),
  configuredProgram rhsArguments (NLAFFTClientBatchedNodeInterpolationProgram.batchProgram K),
  configuredProgram QArguments (NLAFFTClientCauchyNodeProductExecution.nodeProgram K),
  configuredProgram remainderArguments (NLAFFTClientBatchedGeneralQRemainderExecution.remainderProgram K scheme),
  configuredProgram copyDownArguments copyWordsProgram,
  configuredProgram evaluationArguments (NLAFFTClientBatchedNodeEvaluationBatchProgram.batchProgram K),
  configuredProgram denominatorArguments (NLAFFTClientBatchedNodeEvaluationExecution.rowProgram K),
  configuredProgram quotientArguments NLACauchyQuotientBatchProgram.batchProgram,
  configuredProgram outputArguments NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  program returnAssignments]

def chain : List Program → Program
 | [] => [.halt]
 | first::rest => sequenceProgram first (chain rest)

def rootProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
 chain (stages K scheme)

theorem stages_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
 (stages K scheme).length=14 := by rfl

theorem chain_length (programs : List Program) :
 (chain programs).length=(programs.map List.length).sum+1 := by
 induction programs with
 | nil => rfl
 | cons first rest ih =>
   simp [chain,sequenceProgram,embedProgram,firstPrefix,ih,Nat.add_assoc]

theorem return_length : returnAssignments.length=7 := by rfl

end NLAFFTClientCauchyDenseProgram
end
