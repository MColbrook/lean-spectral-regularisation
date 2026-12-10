module

public import SpectralRegularisation.Implementation.RootSeedBlockEmbeddingWork

@[expose] public section

/-! Coordinate transport of the checked two-coordinate norm/inverse bounds.
The equivalence is a mathematical indexing device, not a runtime input.
Constructing it from two distinct coordinates is a separate pure obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoordinateEmbedding
open DeterministicSpectralRegularisation Matrix
open NLARootSeedPairAlgebra NLARootSeedPairNormalization NLARootSeedBlockEmbedding
open scoped Matrix.Norms.L2Operator ComplexConjugate

def alongEquiv {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) (M : PairMatrix) : CMatrix n :=
  (extendPair m M).submatrix e e

theorem alongEquiv_one {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) :
    alongEquiv e 1=1 := by
  ext i j
  simp [alongEquiv,extendPair_one,Matrix.one_apply]

theorem alongEquiv_mul {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) (M N : PairMatrix) :
    alongEquiv e M*alongEquiv e N=alongEquiv e (M*N) := by
  simpa only [alongEquiv,extendPair_mul] using
    Matrix.submatrix_mul_equiv (extendPair m M) (extendPair m N) e e e

theorem alongEquiv_conjTranspose {n m : ℕ}
    (e : Fin n≃Fin 2 ⊕ Fin m) (M : PairMatrix) :
    (alongEquiv e M)ᴴ=alongEquiv e Mᴴ := by
  unfold alongEquiv
  rw [← extendPair_conjTranspose]
  rfl

theorem alongEquiv_scalar_one {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) (c : ℝ) :
    alongEquiv e (c • (1:PairMatrix))=
      Matrix.diagonal (fun i => scalarWeights m c (e i)) := by
  unfold alongEquiv
  rw [extendPair_scalar_one]
  ext i j
  simp [Matrix.diagonal]

theorem alongEquiv_gram {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) (M : PairMatrix)
    (c : ℝ) (hGram : Mᴴ*M=c • (1:PairMatrix)) :
    (alongEquiv e M)ᴴ*alongEquiv e M=
      Matrix.diagonal (fun i => scalarWeights m c (e i)) := by
  rw [alongEquiv_conjTranspose,alongEquiv_mul,hGram,alongEquiv_scalar_one]

theorem alongEquiv_norm_le {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m) (M : PairMatrix)
    (c bound : ℝ) (hGram : Mᴴ*M=c • (1:PairMatrix))
    (hc : 0≤c) (hcb : c≤bound^2) (hb : 1≤bound) :
    ‖alongEquiv e M‖≤bound := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (alongEquiv e M)
  rw [alongEquiv_gram e M c hGram,Matrix.l2_opNorm_diagonal] at hn
  have hwAll := scalarWeights_norm_le m c (bound^2) hc hcb (by nlinarith)
  have hw : ‖fun i : Fin n => scalarWeights m c (e i)‖≤bound^2 := by
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg bound)).mpr
    intro i
    exact le_trans (norm_le_pi_norm (scalarWeights m c) (e i)) hwAll
  nlinarith

theorem alongEquiv_left_norm {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m)
    (a b : ℂ) (s : ℝ) (hE : 0<energy a b) (hLower : energy a b≤s^2) :
    ‖alongEquiv e (left a b s)‖≤1 := by
  have hc : energy a b/s^2≤1 := (div_le_one (lt_of_lt_of_le hE hLower)).mpr hLower
  exact alongEquiv_norm_le e _ (energy a b/s^2) 1 (left_gram a b s)
    (div_nonneg (le_of_lt hE) (sq_nonneg _)) (by simpa using hc) (by norm_num)

theorem alongEquiv_right_norm {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m)
    (a b : ℂ) (s eps : ℝ) (hE : 0<energy a b) (heps : 0≤eps)
    (hUpper : s^2≤(1+eps)^2*energy a b) :
    ‖alongEquiv e (right a b s)‖≤1+eps := by
  exact alongEquiv_norm_le e _ (s^2/energy a b) (1+eps)
    (right_gram a b s (ne_of_gt hE)) (div_nonneg (sq_nonneg _) (le_of_lt hE))
    ((div_le_iff₀ hE).mpr hUpper) (by linarith)

theorem alongEquiv_left_inverse {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m)
    (a b : ℂ) (s : ℝ) (hs : s≠0) (hE : energy a b≠0) :
    alongEquiv e (left a b s)*alongEquiv e (right a b s)=1 := by
  rw [alongEquiv_mul,left_mul_right a b s hs hE,alongEquiv_one]

theorem alongEquiv_right_inverse {n m : ℕ} (e : Fin n≃Fin 2 ⊕ Fin m)
    (a b : ℂ) (s : ℝ) (hs : s≠0) (hE : energy a b≠0) :
    alongEquiv e (right a b s)*alongEquiv e (left a b s)=1 := by
  rw [alongEquiv_mul,right_mul_left a b s hs hE,alongEquiv_one]

theorem coordinate_rational_elimination_bounds {n m : ℕ}
    (e : Fin n≃Fin 2 ⊕ Fin m) (a b : ℂ) (s eps : ℝ)
    (hs : s≠0) (hE : 0<energy a b) (heps : 0≤eps)
    (hLower : energy a b≤s^2) (hUpper : s^2≤(1+eps)^2*energy a b) :
    alongEquiv e (left a b s)*alongEquiv e (right a b s)=1 ∧
    alongEquiv e (right a b s)*alongEquiv e (left a b s)=1 ∧
    ‖alongEquiv e (left a b s)‖≤1 ∧ ‖alongEquiv e (right a b s)‖≤1+eps := by
  exact ⟨alongEquiv_left_inverse e a b s hs (ne_of_gt hE),
    alongEquiv_right_inverse e a b s hs (ne_of_gt hE),
    alongEquiv_left_norm e a b s hE hLower,
    alongEquiv_right_norm e a b s eps hE heps hUpper⟩

end NLARootSeedCoordinateEmbedding
end
