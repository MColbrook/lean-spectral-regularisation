module


public import SpectralRegularisation.Implementation.RootAssemblyEvaluatedStageWork
public import SpectralRegularisation.Implementation.RootAssemblyReturnedChildOutputWork
public import SpectralRegularisation.Implementation.RootAssemblyChildReceiverWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open NLARootAssemblyPhysicalChild Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateReturn NLARootAssemblyChildReceiver
 NLARootAssemblyFirstNonterminal NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

def trailingBlock (n m : ℕ) (s : MachineState) := (readMatrix s.memory (s.indices 91065) n).submatrix (trailing n m) (trailing n m)
def newBlock (n m : ℕ) (s : MachineState) (o : Output (n-m)) (z : ℂ) :=
  (2:ℂ) • (childMatrix n m s+o.perturbation) + z • (1 : CMatrix (n-m))

theorem trailing_factorization {n m : ℕ} (s : MachineState) (o : Output (n-m)) (z : ℂ) (δ : ℝ)
    (hd : 0<δ) (child : Eigensystem (childMatrix n m s) (δ/64) o) (small : ‖z‖<δ/1024) :
    newBlock n m s o z = o.eigenbasis * diagonal (fun j=>2*o.eigenvalues j+z) * o.inverseEigenbasis ∧
    ‖newBlock n m s o z-trailingBlock n m s‖<33*δ/1024 := by
  constructor
  · exact NLARootAssemblyStage.doubled_shifted_basis o.eigenvalues _ _ _ z child.rightInverse child.factorization
  · apply NLARootAssemblyPerturbation.trailing_error (trailingBlock n m s) (childMatrix n m s+o.perturbation) z δ
    · change ‖childMatrix n m s+o.perturbation-childMatrix n m s‖<δ/64
      rw [add_sub_cancel_left]
      linarith only [child.perturbation,hd]
    · exact small

end NLARootAssemblyGridOrigin
end
