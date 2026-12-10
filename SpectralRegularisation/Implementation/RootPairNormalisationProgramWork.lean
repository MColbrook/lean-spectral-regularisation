module

public import SpectralRegularisation.Implementation.RootPairNormalisationBranchWork
public import SpectralRegularisation.Implementation.RootPairNormalisationMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def positiveProgram : Program := sequenceProgram feedProgram
  (sequenceProgram NLARootPositiveSquareBisectionProgram.bisectionProgram positiveFinishProgram)

def normalisationProgram : Program := sequenceProgram saveProgram
  (sequenceProgram NLARootPairScaling.scalingProgram
    (sequenceProgram cacheProgram (selectProgram zeroFinishProgram positiveProgram)))

structure Frame (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  indices : ∀ i,i=0 ∨ 3 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,40 ≤ i → final.registers i=initial.registers i

structure CacheWords (initial current : MachineState) : Prop where
  scale : current.registers 20=pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  component0 : current.registers 21=initial.registers 0/pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  component1 : current.registers 22=initial.registers 1/pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  component2 : current.registers 23=initial.registers 2/pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  component3 : current.registers 24=initial.registers 3/pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  squareSum : current.registers 25=pairQ (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  flag : current.registers 26=if current.registers 20=0 then 0 else 1
  original0 : current.registers 30=initial.registers 0
  original1 : current.registers 31=initial.registers 1
  original2 : current.registers 32=initial.registers 2
  original3 : current.registers 33=initial.registers 3

structure Ready (initial current : MachineState) extends CacheWords initial current : Prop where
  scaleArg : current.registers 4=current.registers 20
  componentArg0 : current.registers 5=current.registers 21
  componentArg1 : current.registers 6=current.registers 22
  componentArg2 : current.registers 7=current.registers 23
  componentArg3 : current.registers 8=current.registers 24
  squareSumArg : current.registers 9=current.registers 25
  flagArg : current.registers 16=current.registers 26

end NLARootPairNormalisation
end
