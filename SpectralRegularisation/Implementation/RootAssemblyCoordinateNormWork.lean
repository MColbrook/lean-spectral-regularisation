module


public import SpectralRegularisation.Implementation.RootAssemblyBasisProjectorsWork

@[expose] public section

noncomputable section
namespace NLARootAssemblyRetainedCoordinates
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
/-- The padding argument follows the checked Fin-indexed
`NLARootAssemblyPhysicalChild.principal_norm`, with arbitrary finite index types. -/
theorem principal_norm {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (e : k ↪ n) (M : Matrix n n ℂ) :
    ‖M.submatrix e e‖ ≤ ‖M‖ := by
  classical
  let E : Matrix n k ℂ := fun i j => if i = e j then 1 else 0
  have right {a : Type} [Fintype a] (L : Matrix a n ℂ) (i : a) (j : k) :
      (L * E) i j = L i (e j) := by
    change (∑ a : n, L i a * (if a = e j then 1 else 0)) = _
    simp [mul_ite]
  have left {a : Type} [Fintype a] (L : Matrix n a ℂ) (i : k) (j : a) :
      (Eᴴ * L) i j = L (e i) j := by
    change (∑ a : n, star (if a = e i then (1:ℂ) else 0) * L a j) = _
    simp [apply_ite, ite_mul]
  have hId : Eᴴ * E = 1 := by
    ext i j
    rw [left]
    simp [E, Matrix.one_apply, e.injective.eq_iff]
  have hi : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by simp)
  have hE : ‖E‖ ≤ 1 := by
    rw [← hId, Matrix.l2_opNorm_conjTranspose_mul_self] at hi
    nlinarith [norm_nonneg E]
  have hEc : ‖Eᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have heq : Eᴴ * M * E = M.submatrix e e := by
    ext i j
    rw [right, left]
    rfl
  rw [←heq]
  calc
    ‖Eᴴ * M * E‖ ≤ ‖Eᴴ * M‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Eᴴ‖ * ‖M‖) * ‖E‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- A simultaneous permutation of rows and columns preserves the operator norm. -/
theorem norm_reindex {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (e : k ≃ n) (M : Matrix n n ℂ) : ‖M.submatrix e e‖=‖M‖ := by
  apply le_antisymm (principal_norm e.toEmbedding M)
  have rev:=principal_norm e.symm.toEmbedding (M.submatrix e e)
  have inv : (M.submatrix e e).submatrix e.symm e.symm=M := by ext i j;simp [Matrix.submatrix]
  change ‖(M.submatrix e e).submatrix e.symm e.symm‖≤_ at rev
  rwa [inv] at rev

end NLARootAssemblyRetainedCoordinates
end
