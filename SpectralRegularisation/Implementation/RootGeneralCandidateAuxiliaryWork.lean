module

public import SpectralRegularisation.Implementation.RootGeneralCandidateCoordinatesWork

@[expose] public section

/-! Obtain the actual r+2 auxiliary generators from the accepted three-term
displacement identity, reindexing its two singleton factors into the machine's
ordinary Fin (r+2) memory layout. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection

def generatorIndices (r : ℕ) : Fin (r+2) ≃ (Fin 1 ⊕ (Fin r ⊕ Fin 1)) :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))).symm

def auxiliaryLeft {n r : ℕ} (H Y : CMatrix n) (Q : Matrix (Fin n) (Fin r) ℂ) :
    Matrix (Fin n) (Fin (r+2)) ℂ :=
  (Matrix.fromCols (onesColumn n) (Matrix.fromCols (H*(-Q)) (H*Y*onesColumn n))).submatrix id (generatorIndices r)

def auxiliaryRight {n r : ℕ} (Y H : CMatrix n) (G : Matrix (Fin r) (Fin n) ℂ) :
    Matrix (Fin (r+2)) (Fin n) ℂ :=
  (Matrix.fromRows (onesRow n*Y*H) (Matrix.fromRows (G*H) (onesRow n))).submatrix (generatorIndices r) id

theorem resolvent_coordinates {n r : ℕ} (lambda z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin n) ℂ) :
    coordinates lambda z Q G=resolventArray lambda z Q G := by
  apply Matrix.ext
  intro i j
  rw [coordinates_entry]
  simp only [resolventArray,div_eq_mul_inv,mul_comm]

theorem auxiliary_displacement {n r : ℕ} (a b lambda z : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (G : Matrix (Fin r) (Fin n) ℂ)
    (h1 : ∀ i j,a i≠lambda j) (h2 : ∀ i j,z j≠lambda i) (h3 : ∀ i j,z i≠b j) :
    let L:=cauchyArray a lambda
    let U:=cauchyArray z b
    let Y:=coordinates lambda z Q G
    diagonal a*(L*Y*U)-(L*Y*U)*diagonal b=auxiliaryLeft L Y Q*auxiliaryRight Y U G := by
  dsimp only
  rw [resolvent_coordinates]
  have h:=(resolvent_cauchy_auxiliary_generators a b lambda z Q G h1 h2 h3).1
  refine h.trans ?_
  exact (Matrix.submatrix_mul_equiv _ _ id (generatorIndices r) id).symm

end NLARootGeneralCandidate
end
