module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootBatchQRGramPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

/-- Read the two coefficients of an entry directly from the column-major dense bank. -/
def storedBasis (s : MachineState) (port n : ℕ) (imag : Bool) (row col : ℕ) : ℝ :=
  s.memory (s.indices port + denseOffset n col row + (if imag then 1 else 0))

theorem stored_basis_matrix {n : ℕ} {s : MachineState} {port : ℕ} {Q : CMatrix n}
    (words : ∀ i j : Fin n, bankEntry s port n j.val i.val = Q i j) :
    finalBasisMatrix n (storedBasis s port n) = Q := by
  ext i j : 1
  simpa [finalBasisMatrix,groupEntry,storedBasis,bankEntry] using words i j

theorem panel_estimates_of_prefix {n : ℕ} {x : Fin n → EuclideanSpace ℂ (Fin n)} {b : Fin n → ℕ}
    {Q R : CMatrix n} {s : MachineState} {port : ℕ}
    (words : ∀ i j : Fin n, bankEntry s port n j.val i.val = Q i j) (cert : QRPrefix le_rfl x b Q R) :
    (∀ i, ‖mixedQRColumn (storedBasis s port n) R i - x i‖ ≤ 1/(groupScale (b i))^8) ∧
    (∀ i j, i ≤ j → ‖((finalBasisMatrix n (storedBasis s port n))ᴴ*(finalBasisMatrix n (storedBasis s port n))-1) i j‖ ≤ 1/(groupScale (b j))^2) := by
  have eq := stored_basis_matrix words
  constructor
  · intro i
    unfold mixedQRColumn
    rw [eq]
    simpa [rebuiltColumn,coefficientIndex,columnAccuracy,groupScale,one_div] using cert.reconstruction i
  · intro i j h
    rw [eq]
    simpa [coefficientIndex,columnAccuracy,groupScale,one_div] using cert.gram i j h
end NLARootMixedQR
end
