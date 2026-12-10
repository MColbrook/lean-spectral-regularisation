module

public import SpectralRegularisation.Implementation.RootAssemblyPhysicalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyCoordinateCompletionWork

@[expose] public section

namespace NLARootAssemblyRetainedInput

open DeterministicSpectralRegularisation Matrix WithLp
open NLARootAssemblyCoordinateCompletion NLARootAssemblyPhysicalChild
open scoped Matrix.Norms.L2Operator BigOperators

def col {n : ℕ} (X : CMatrix n) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => X i j)

/-- The selected columns of the eigenbasis are extended by standard coordinates
in the same selected order. Both independence and all retained eigenequations
are derived from the two stored inverse identities and the diagonalization. -/
theorem retained_eigensystem {n p : ℕ} (hp : p ≤ n) (r : Fin p ↪ Fin n)
    (B X W : CMatrix n) (v : Fin n → ℂ) (hXW : X*W=1) (hWX : W*X=1)
    (hB : B = X * diagonal v * W) :
    ∃ g : Fin n → EuclideanSpace ℂ (Fin n), LinearIndependent ℂ g ∧
      (∀ i : Fin p, g (Fin.castLE hp i) = col X (r i)) ∧
      (∀ j : Fin n, p ≤ j.val → ∃ k : Fin n, g j = EuclideanSpace.single k (1:ℂ)) ∧
      ∀ j : Fin n, ∀ hj : j.val < p,
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B (g j) = v (r ⟨j.val,hj⟩) • g j := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  have hu : IsUnit X := ⟨⟨X,W,hXW,hWX⟩,rfl⟩
  have hc : LinearIndependent ℂ (col X) :=
    (Matrix.linearIndependent_cols_of_isUnit hu).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨g,hg,hpre,htail⟩ := complete_standard hp (fun i => col X (r i)) (hc.comp r r.injective)
  refine ⟨g,hg,hpre,htail,?_⟩
  intro j hj
  let i : Fin p := ⟨j.val,hj⟩
  have eq : Fin.castLE hp i = j := Fin.ext rfl
  have hgcol : g j = col X (r i) := eq ▸ hpre i
  rw [hgcol]
  have hinter : B*X = X*diagonal v := by rw [hB,Matrix.mul_assoc (X*diagonal v),hWX,Matrix.mul_one]
  apply PiLp.ext
  intro a
  change (B*X) a (r i) = v (r i) * X a (r i)
  rw [hinter,Matrix.mul_diagonal,mul_comm]

/-- Every diagonal compression, including both the leading and trailing blocks,
satisfies the sharper bound used at the block-assembly interface. -/
theorem old_compression_bound {n k : ℕ} (e : Fin k ↪ Fin n) (A B S J : CMatrix n)
    (δ : ℝ) (hA : ‖A‖ ≤ 1) (hB : ‖B-A‖ < δ/3) (hSJ : ‖S‖*‖J‖ ≤ 1.02) :
    ‖(J*B*S).submatrix e e‖ ≤ 1.02*(1+δ/3) := by
  have hb : ‖B‖ ≤ 1+δ/3 := by
    calc
      ‖B‖ = ‖B-A+A‖ := by rw [sub_add_cancel]
      _ ≤ ‖B-A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ 1+δ/3 := by linarith
  calc
    ‖(J*B*S).submatrix e e‖ ≤ ‖J*B*S‖ := principal_norm e _
    _ ≤ ‖J*B‖*‖S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖J‖*‖B‖)*‖S‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ = (‖S‖*‖J‖)*‖B‖ := by ring
    _ ≤ 1.02*‖B‖ := mul_le_mul_of_nonneg_right hSJ (norm_nonneg _)
    _ ≤ 1.02*(1+δ/3) := by gcongr

end NLARootAssemblyRetainedInput
