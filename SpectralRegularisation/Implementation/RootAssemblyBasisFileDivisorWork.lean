module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileAxpyWork
public import SpectralRegularisation.Implementation.RootAssemblyPaddedArrayDivisorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyPaddedBasis

def differenceProducts:=sequenceProgram (multiply 17 16 19) (multiply 16 17 20)
def differenceSums:=sequenceProgram (addScaled (-1) 20 19) (addScaled 1 18 19)
def formDivisor:=sequenceProgram differenceProducts differenceSums
def divisorValue {n:ℕ}:File n→File n:=(scaledSum 1 18 19 ∘ scaledSum (-1) 20 19) ∘ (times 16 17 20 ∘ times 17 16 19)
def divisorCost (n:ℕ):=((50*(n+1)^3+7)+1+(50*(n+1)^3+7))+1+((18*(n*n)+5*n+18)+1+(18*(n*n)+5*n+18))

theorem divisor_runs (n base:ℕ):Runs n base formDivisor (divisorCost n) divisorValue:=
  compose (compose (multiply_runs n base 17 16 19 (by decide) (by decide))
      (multiply_runs n base 16 17 20 (by decide) (by decide)))
    (compose (add_scaled_runs n base (-1) 20 19 (by decide)) (add_scaled_runs n base 1 18 19 (by decide)))

theorem divisor_value {n:ℕ} (M:File n) (s:Fin n→ℂ)
    (diag:M 16=Matrix.diagonal s) (ones:M 17=fun _ _=>1) (eye:M 18=1):
    divisorValue M 19=squareDivisor s:=by
  have v:divisorValue M 19=M 17*M 16-M 16*M 17+M 18:=by
    simp [divisorValue,scaledSum,times,Function.update_apply,sub_eq_add_neg,add_comm,add_assoc,add_left_comm]
  rw [v,diag,ones,eye]
  exact square_divisor_formula s

end NLARootAssemblyBasisFile
end
