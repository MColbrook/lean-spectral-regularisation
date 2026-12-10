module

public import SpectralRegularisation

@[expose] public section

/-! Exact algebra of the paper's initial separation from the old poles.
These are the actual directions X*1 and W^H*1 with positive real scales.
The accepted rank-one characteristic/projector identities are reused with
attribution. Norm bounds, scale selection, discriminant retention and the
actual ordinary direction-producing program are separate obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirections
open DeterministicSpectralRegularisation Matrix Polynomial
open scoped BigOperators

def rightDirection {n : ℕ} (X : CMatrix n) (a : ℝ) : Fin n → ℂ :=
  (a:ℂ) • X.mulVec (fun _ => 1)

def leftDirection {n : ℕ} (W : CMatrix n) (b : ℝ) : Fin n → ℂ :=
  (b:ℂ) • Wᴴ.mulVec (fun _ => 1)

theorem right_coordinates {n : ℕ} (X W : CMatrix n) (hWX : W*X=1) (a : ℝ) (i : Fin n) :
    (W.mulVec (rightDirection X a)) i=(a:ℂ) := by
  unfold rightDirection
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hWX,Matrix.one_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul,mul_one]

theorem left_coordinates {n : ℕ} (X W : CMatrix n) (hWX : W*X=1) (b : ℝ) (i : Fin n) :
    (∑ r : Fin n,star (leftDirection W b r)*X r i)=(b:ℂ) := by
  have hAdj : Xᴴ*Wᴴ=1 := by rw [←Matrix.conjTranspose_mul,hWX,Matrix.conjTranspose_one]
  have h : Xᴴ.mulVec (leftDirection W b)=(fun _ : Fin n => (b:ℂ)) := by
    unfold leftDirection
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hAdj,Matrix.one_mulVec]
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,mul_one]
  have hi := congrArg star (congrFun h i)
  simpa [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,mul_comm] using hi

theorem overlap_constant {n : ℕ} (X W : CMatrix n) (hWX : W*X=1)
    (a b : ℝ) (i : Fin n) :
    projectorOverlap (basisProjector X W i) (rightDirection X a) (leftDirection W b)=
      (a:ℂ)*(b:ℂ) := by
  rw [basisProjector_overlap_factor,left_coordinates X W hWX b i]
  have h := right_coordinates X W hWX a i
  change (b:ℂ)*(W.mulVec (rightDirection X a)) i=(a:ℂ)*(b:ℂ)
  rw [h,mul_comm]

theorem old_pole_eval {n : ℕ} (B X W : CMatrix n) (values : Fin n → ℂ)
    (hXW : X*W=1) (hWX : W*X=1) (hB : B=X*diagonal values*W)
    (a b : ℝ) (t : ℂ) (i : Fin n) :
    (B+t • outerProduct (rightDirection X a) (leftDirection W b)).charpoly.eval (values i)=
      -t*((a:ℂ)*(b:ℂ))*B.charpoly.derivative.eval (values i) := by
  have hRoot : B.charpoly.eval (values i)=0 :=
    (isRoot_of_diagonalization_iff B X W values hWX hB _).mpr ⟨i,rfl⟩
  rw [charpoly_rankOne_affine,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,hRoot,
    rankOnePencilCoefficient_eval_eigenvalue B X W values hXW hWX hB,
    overlap_constant X W hWX a b i]
  ring

theorem old_pole_not_root {n : ℕ} (B X W : CMatrix n) (values : Fin n → ℂ)
    (hXW : X*W=1) (hWX : W*X=1) (hB : B=X*diagonal values*W)
    (hValues : Function.Injective values) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (t : ℂ) (ht : t≠0) (i : Fin n) :
    ¬(B+t • outerProduct (rightDirection X a) (leftDirection W b)).charpoly.IsRoot (values i) := by
  change (B+t • outerProduct (rightDirection X a) (leftDirection W b)).charpoly.eval (values i)≠0
  rw [old_pole_eval B X W values hXW hWX hB a b t i]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ha))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hb))))
    (charpoly_derivative_eval_eigenvalue_ne_zero B X W values hWX hB hValues i)

theorem new_roots_away {n : ℕ} (B X W : CMatrix n) (values : Fin n → ℂ)
    (hXW : X*W=1) (hWX : W*X=1) (hB : B=X*diagonal values*W)
    (hValues : Function.Injective values) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (t : ℂ) (ht : t≠0) (z : ℂ)
    (hz : (B+t • outerProduct (rightDirection X a) (leftDirection W b)).charpoly.IsRoot z)
    (i : Fin n) : z≠values i := by
  intro he
  exact old_pole_not_root B X W values hXW hWX hB hValues a b ha hb t ht i (he ▸ hz)

end NLARootOldPoleDirections
end
