module

public import SpectralRegularisation.Implementation.StructuredInverseDFSLayoutWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSLayoutProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAStructuredInverseDFSLayout

def layoutArguments : List Assignment := [
  .mul 6060 6000 6000,.mul 6020 6060 6012,
  .mul 6061 6000 6004,.mul 6021 6061 6012,
  .mul 6062 6002 6002,.mul 6022 6062 6012,
  .mul 6063 6002 6004,.mul 6023 6063 6012,
  .mul 6024 6002 6012,.mul 6025 6000 6012,
  .add 6026 6003 6020,.add 6027 6026 6021,.add 6028 6027 6021,.add 6029 6028 6025,
  .add 6030 6029 6010,.add 6031 6030 6022,.add 6032 6031 6022,.add 6033 6032 6022,
  .add 6034 6033 6022,.add 6035 6034 6023,.add 6036 6035 6023,
  .add 6037 6036 6010,.add 6038 6037 6023,.add 6039 6038 6023,.add 6040 6039 6023,
  .add 6041 6040 6023,.add 6042 6041 6022,.add 6043 6042 6022,.add 6044 6043 6022,
  .add 6045 6044 6022,.add 6046 6045 6022,
  .add 6047 6026 6023,.add 6048 6028 6024,
  .add 6049 6046 6022,.add 6050 6049 6023,.add 6051 6050 6023,
  .sub 6052 6046 6003]

def cachePairs (N n w base : ℕ) : List (ℕ × ℕ) := [
  (6020,2*N*N),(6021,2*N*w),(6022,2*n*n),(6023,2*n*w),(6024,2*n),(6025,2*N),
  (6026,inputU N w base),(6027,inputV N w base),(6028,inputNodes N w base),(6029,inputEnd N w base),
  (6030,principal N n w base),(6031,upper N n w base),(6032,lower N n w base),(6033,lowerRight N n w base),
  (6034,leftV N n w base),(6035,rightV N n w base),(6036,firstBase N n w base),
  (6037,NLAStructuredInverseSchurProgram.leftFactor (firstData N n w base)),
  (6038,NLAStructuredInverseSchurProgram.rightFactor (firstData N n w base)),
  (6039,NLAStructuredInverseSchurProgram.schurU (firstData N n w base)),
  (6040,NLAStructuredInverseSchurProgram.schurV (firstData N n w base)),
  (6041,NLAStructuredInverseSchurProgram.upperSolve (firstData N n w base)),
  (6042,NLAStructuredInverseSchurProgram.lowerSolve (firstData N n w base)),
  (6043,NLAStructuredInverseSchurProgram.correction (firstData N n w base)),
  (6044,NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)),
  (6045,secondInverse N n w base),(6046,childBase N n w base),
  (6047,inputU N w base+2*n*w),(6048,inputNodes N w base+2*n),
  (6049,inputU n w (childBase N n w base)),(6050,inputV n w (childBase N n w base)),
  (6051,inputNodes n w (childBase N n w base)),(6052,nodeSpan N n w)]

def CacheValues (N n w base : ℕ) (s : MachineState) : Prop :=
  ∀ pair ∈ cachePairs N n w base, s.indices pair.1 = pair.2

end NLAStructuredInverseDFSLayoutProgram
