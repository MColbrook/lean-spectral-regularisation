module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileAxpyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def prepareLeft:=sequenceProgram (multiply 10 3 12) (sequenceProgram (addScaled (-1) 12 1) (addScaled 1 3 1))
def leftValue {n:ℕ}:File n→File n:=(scaledSum 1 3 1 ∘ scaledSum (-1) 12 1) ∘ times 10 3 12
def basisCost (n:ℕ):=(50*(n+1)^3+7)+1+((18*(n*n)+5*n+18)+1+(18*(n*n)+5*n+18))

theorem prepare_left_runs (n base:ℕ) : Runs n base prepareLeft (basisCost n) leftValue:=
  compose (multiply_runs n base 10 3 12 (by decide) (by decide))
    (compose (add_scaled_runs n base (-1) 12 1 (by decide)) (add_scaled_runs n base 1 3 1 (by decide)))

def finishBases:=sequenceProgram (sequenceProgram prepareRight prepareLeft)
  (sequenceProgram (multiply 5 11 14) (multiply 1 6 15))
def basisValues {n:ℕ}:File n→File n:=(times 1 6 15 ∘ times 5 11 14) ∘ (leftValue ∘ rightValue)
def finishCost (n:ℕ):=(basisCost n+1+basisCost n)+1+((50*(n+1)^3+7)+1+(50*(n+1)^3+7))

/-- The actual two similarities follow both block-basis formulas. The
ordinary program produces both matrices in one execution. -/
theorem finish_runs (n base:ℕ) : Runs n base finishBases (finishCost n) basisValues:=
  compose (compose (prepare_right_runs n base) (prepare_left_runs n base))
    (compose (multiply_runs n base 5 11 14 (by decide) (by decide))
      (multiply_runs n base 1 6 15 (by decide) (by decide)))

theorem basis_values {n:ℕ} (M:File n):
    basisValues M 14=M 5*(M 0+M 2+M 0*M 10) ∧ basisValues M 15=(M 1+M 3-M 10*M 3)*M 6:=by
  constructor <;> simp [basisValues,leftValue,rightValue,scaledSum,times,Function.update_apply,sub_eq_add_neg,
    add_comm,add_assoc,add_left_comm]

theorem finish_clock (n:ℕ):finishCost n≤300*(n+1)^3+160:=by
  dsimp [finishCost,basisCost]
  nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end NLARootAssemblyBasisFile
end
