module

public import SpectralRegularisation.Implementation.PolynomialFullGcdEuclideanExecutionWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdLeadingReadWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdWeightExecutionWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMatrixUpdateExecutionWork

@[expose] public section

/-! One concrete nonbase continuation: divide, read actual leading words,
update the prefix scalar and construct E(q)T. The caller branches to this
code only after the computed half-round has a nonzero second polynomial. -/
noncomputable section
namespace NLAPolynomialFullGcdNonbaseProgram
open DeterministicSpectralRegularisation
open NLAPolynomialFirstReturn (sequence)

def nonbaseProgram (k : ℕ) : Program := sequence
  (NLAPolynomialFullGcdEuclideanProgram.continuationProgram k)
  (sequence NLAPolynomialFullGcdLeadingRead.leadingProgram
    (sequence NLAPolynomialFullGcdWeightProgram.weightProgram
      (NLAPolynomialFullGcdMatrixUpdateProgram.updateProgram k)))

def nonbaseClock (k P N M : ℕ) : ℕ :=
  let L:=N-(M-1)
  let Q:=NLATruncatedReciprocalMachine.workCapacity M L
  let K:=Nat.clog 2 (max M L)
  let W:=P+Q
  K*(2*NLAToomRootExecution.rootClock k Q+48*Q+102)+2*NLAToomRootExecution.rootClock k Q+
    113*Q+52*N+11*L+72*M+3*K+503+16+
    22*(Nat.clog 2 N+Nat.clog 2 M+Nat.clog 2 ((N-1)*(M-1)+1))+121+
    8*NLAToomRootExecution.rootClock k W+151*W+88*(2*W-1)+76*P+665+3

end NLAPolynomialFullGcdNonbaseProgram
end
