module

public import SpectralRegularisation.Implementation.RootSeedPairNormalizationWork

@[expose] public section

/-! Extending the computed two-coordinate elimination by identity.
All norms are the Euclidean induced operator norms. Mathlib's fromBlocks,
conjugate-transpose, diagonal norm and Pi norm lemmas are reused.
These are mathematical matrix facts, not yet a Hessenberg execution theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedBlockEmbedding
open Matrix NLARootSeedPairAlgebra NLARootSeedPairNormalization
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev ExtendedMatrix (m : ℕ) :=
  Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ

def extendPair (m : ℕ) (M : PairMatrix) : ExtendedMatrix m :=
  Matrix.fromBlocks M 0 0 1

def scalarWeights (m : ℕ) (c : ℝ) : Fin 2 ⊕ Fin m→ℂ :=
  Sum.elim (fun _ => (c:ℂ)) (fun _ => 1)

theorem extendPair_one (m : ℕ) : extendPair m 1=1 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [extendPair,Matrix.one_apply]

theorem extendPair_mul (m : ℕ) (M N : PairMatrix) :
    extendPair m M*extendPair m N=extendPair m (M*N) := by
  simp [extendPair,Matrix.fromBlocks_multiply]

theorem extendPair_conjTranspose (m : ℕ) (M : PairMatrix) :
    (extendPair m M)ᴴ=extendPair m Mᴴ := by
  simp [extendPair,Matrix.fromBlocks_conjTranspose]

theorem extendPair_scalar_one (m : ℕ) (c : ℝ) :
    extendPair m (c • (1:PairMatrix))=Matrix.diagonal (scalarWeights m c) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [extendPair,scalarWeights,Matrix.diagonal,Matrix.one_apply]

theorem scalarWeights_norm_le (m : ℕ) (c bound : ℝ)
    (hc : 0≤c) (hcb : c≤bound) (hb : 1≤bound) :
    ‖scalarWeights m c‖≤bound := by
  apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one hb)).mpr
  intro i
  rcases i with i|i
  · simpa [scalarWeights,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using hcb
  · simpa [scalarWeights] using hb

theorem extendPair_gram (m : ℕ) (M : PairMatrix) (c : ℝ)
    (hGram : Mᴴ*M=c • (1:PairMatrix)) :
    (extendPair m M)ᴴ*extendPair m M=Matrix.diagonal (scalarWeights m c) := by
  rw [extendPair_conjTranspose,extendPair_mul,hGram,extendPair_scalar_one]

theorem extendPair_norm_le (m : ℕ) (M : PairMatrix) (c bound : ℝ)
    (hGram : Mᴴ*M=c • (1:PairMatrix)) (hc : 0≤c)
    (hcb : c≤bound^2) (hb : 1≤bound) :
    ‖extendPair m M‖≤bound := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (extendPair m M)
  rw [extendPair_gram m M c hGram,Matrix.l2_opNorm_diagonal] at hn
  have hw := scalarWeights_norm_le m c (bound^2) hc hcb (by nlinarith)
  nlinarith

theorem left_gram (a b : ℂ) (s : ℝ) :
    (left a b s)ᴴ*left a b s=(energy a b/s^2:ℝ) • (1:PairMatrix) := by
  simp only [NLARootSeedPairNormalization.left,Matrix.conjTranspose_smul,star_trivial,
    coefficient_conjTranspose,smul_mul_smul,adjoint_mul_coefficient_real,smul_smul]
  congr 1
  simp only [div_eq_mul_inv,inv_pow,pow_two]
  ring

theorem right_gram (a b : ℂ) (s : ℝ) (hE : energy a b≠0) :
    (right a b s)ᴴ*right a b s=(s^2/energy a b:ℝ) • (1:PairMatrix) := by
  have hAdj : (adjoint a b)ᴴ=coefficient a b := by
    rw [← coefficient_conjTranspose,Matrix.conjTranspose_conjTranspose]
  simp only [NLARootSeedPairNormalization.right,Matrix.conjTranspose_smul,star_trivial,
    hAdj,smul_mul_smul,coefficient_mul_adjoint_real,smul_smul]
  congr 1
  field_simp

theorem extendPair_left_norm (m : ℕ) (a b : ℂ) (s : ℝ)
    (hE : 0<energy a b) (hLower : energy a b≤s^2) :
    ‖extendPair m (left a b s)‖≤1 := by
  have hc : energy a b/s^2≤1 := (div_le_one (lt_of_lt_of_le hE hLower)).mpr hLower
  exact extendPair_norm_le m _ (energy a b/s^2) 1 (left_gram a b s)
    (div_nonneg (le_of_lt hE) (sq_nonneg _)) (by simpa using hc) (by norm_num)

theorem extendPair_right_norm (m : ℕ) (a b : ℂ) (s eps : ℝ)
    (hE : 0<energy a b) (heps : 0≤eps)
    (hUpper : s^2≤(1+eps)^2*energy a b) :
    ‖extendPair m (right a b s)‖≤1+eps := by
  exact extendPair_norm_le m _ (s^2/energy a b) (1+eps)
    (right_gram a b s (ne_of_gt hE)) (div_nonneg (sq_nonneg _) (le_of_lt hE))
    ((div_le_iff₀ hE).mpr hUpper) (by linarith)

theorem extendPair_left_inverse (m : ℕ) (a b : ℂ) (s : ℝ)
    (hs : s≠0) (hE : energy a b≠0) :
    extendPair m (left a b s)*extendPair m (right a b s)=1 := by
  rw [extendPair_mul,left_mul_right a b s hs hE,extendPair_one]

theorem extendPair_right_inverse (m : ℕ) (a b : ℂ) (s : ℝ)
    (hs : s≠0) (hE : energy a b≠0) :
    extendPair m (right a b s)*extendPair m (left a b s)=1 := by
  rw [extendPair_mul,right_mul_left a b s hs hE,extendPair_one]

theorem extended_rational_elimination_bounds (m : ℕ) (a b : ℂ) (s eps : ℝ)
    (hs : s≠0) (hE : 0<energy a b) (heps : 0≤eps)
    (hLower : energy a b≤s^2) (hUpper : s^2≤(1+eps)^2*energy a b) :
    extendPair m (left a b s)*extendPair m (right a b s)=1 ∧
    extendPair m (right a b s)*extendPair m (left a b s)=1 ∧
    ‖extendPair m (left a b s)‖≤1 ∧ ‖extendPair m (right a b s)‖≤1+eps := by
  exact ⟨extendPair_left_inverse m a b s hs (ne_of_gt hE),
    extendPair_right_inverse m a b s hs (ne_of_gt hE),
    extendPair_left_norm m a b s hE hLower,
    extendPair_right_norm m a b s eps hE heps hUpper⟩

end NLARootSeedBlockEmbedding
end
