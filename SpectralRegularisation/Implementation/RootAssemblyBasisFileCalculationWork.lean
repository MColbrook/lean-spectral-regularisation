module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCopyWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileDivideFromWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileDivisorWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileBothWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyPaddedBasis

def prepareCorrection:=sequenceProgram (sequenceProgram (multiply 1 4 8) (multiply 8 2 9))
  (sequenceProgram formDivisor (move 19 7))
def prepareValue {n:ℕ}:File n→File n:=(assign 19 7 ∘ divisorValue) ∘ (times 8 2 9 ∘ times 1 4 8)
def prepareCost (n:ℕ):=((50*(n+1)^3+7)+1+(50*(n+1)^3+7))+1+(divisorCost n+1+(12*(n*n)+13))

theorem prepare_calculation (n base:ℕ):Runs n base prepareCorrection (prepareCost n) prepareValue:=
  compose (numerator_runs n base) (compose (divisor_runs n base) (move_runs n base 19 7 (by decide)))

theorem prepared_denominator {n:ℕ} (M:File n) (vals:Fin n→ℂ)
    (diag:M 16=Matrix.diagonal vals) (ones:M 17=fun _ _=>1) (eye:M 18=1):
    prepareValue M 7=squareDivisor vals:=by
  let N:File n:=(times 8 2 9 ∘ times 1 4 8) M
  have eq:=divisor_value N vals (by simpa [N,times] using diag)
    (by simpa [N,times] using ones) (by simpa [N,times] using eye)
  simpa only [N,prepareValue,Function.comp_apply,assign,Function.update_self] using eq

def assembleBases:=sequenceProgram prepareCorrection (sequenceProgram divideCorrection finishBases)
def assembledValue {n:ℕ} (vals:Fin n→ℂ) (M:File n):=basisValues (corrected vals (prepareValue M))
def assembledCost (n:ℕ):=prepareCost n+1+(31*(n*n)+15+1+finishCost n)

/-- Compute the Sylvester correction and both similarity products in one
ordinary run, using the physically stored diagonal, ones and identity. -/
theorem assemble_bases {n base:ℕ} (s:MachineState) (layout:Layout n base s) (hn:0<n)
    (vals:Fin n→ℂ) (apart:Function.Injective vals)
    (diag:contents n base s 16=Matrix.diagonal vals) (ones:contents n base s 17=fun _ _=>1)
    (eye:contents n base s 18=1):
    From n base assembleBases (assembledCost n) s (assembledValue vals (contents n base s)):=by
  apply then_from layout (from_runs (prepare_calculation n base) s layout)
  intro g setup first
  have den:contents n base g 7=squareDivisor vals:=by rw [first];exact prepared_denominator _ vals diag ones eye
  apply then_from setup (divide_from g setup hn vals apart den)
  intro f configured second
  have done:=from_runs (finish_runs n base) f configured
  rw [second,first] at done
  exact done

theorem assembled_values {n:ℕ} (vals:Fin n→ℂ) (M:File n):
    let H:=dividedMatrix vals (M 1*M 4*M 2)
    assembledValue vals M 14=M 5*(M 0+M 2+M 0*H) ∧
    assembledValue vals M 15=(M 1+M 3-H*M 3)*M 6:=by
  intro H
  have value:=basis_values (corrected vals (prepareValue M))
  simpa [assembledValue,corrected,prepareValue,assign,divisorValue,scaledSum,times,H] using value

theorem assembled_clock (n:ℕ):assembledCost n≤650*(n+1)^3+350:=by
  have last:=finish_clock n
  dsimp [assembledCost,prepareCost,divisorCost]
  nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end NLARootAssemblyBasisFile
end
