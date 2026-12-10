module

public import SpectralRegularisation.Implementation.RootBatchWeightedReferenceErrorsWork

@[expose] public section

/-! Reconstruction from two stored reference-coordinate vectors. In
the right factor the stored data are a row, so conjugation is explicit
when the Euclidean vector norm is taken. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation

def basisColumn {n : ℕ} (X : CMatrix n) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun r=>X r i)
def basisDualRow {n : ℕ} (W : CMatrix n) (i : Fin n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun j=>star (W i j))
def realisedLeft {n : ℕ} (X : CMatrix n) (a : Fin n→ℂ) : EuclideanSpace ℂ (Fin n) := toLp 2 (X *ᵥ a)
def realisedRight {n : ℕ} (W : CMatrix n) (b : Fin n→ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun t=>star ((b ᵥ* W) t))

theorem left_sum {n : ℕ} (X : CMatrix n) (d : Fin n→ℂ) :
    realisedLeft X d=∑ i,d i • basisColumn X i := by
  unfold basisColumn realisedLeft
  simp_rw [←WithLp.toLp_smul]
  rw [←WithLp.toLp_sum]
  congr 1
  funext j
  simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem right_sum {n : ℕ} (W : CMatrix n) (d : Fin n→ℂ) :
    realisedRight W d=∑ i,star (d i) • basisDualRow W i := by
  unfold basisDualRow realisedRight
  simp_rw [←WithLp.toLp_smul]
  rw [←WithLp.toLp_sum]
  congr 1
  funext j
  simp [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem reconstructed_error {n : ℕ} (X W : CMatrix n) (xw : X*W=1) (u v : EuclideanSpace ℂ (Fin n))
    (a b : Fin n→ℂ) (k : Fin n→ℕ) (e ε : ℝ) (ep : 0≤e) (mesh : 4*(n:ℝ)^2*e≤ε)
    (ac : ∀ i,‖a i-(W *ᵥ (fun j=>u j)) i‖≤2*n*e)
    (bc : ∀ i,‖b i-((fun j=>star (v j)) ᵥ* X) i‖≤2*n*e/(2:ℝ)^(k i))
    (cols : ∀ i,‖basisColumn X i‖≤2) (rows : ∀ i,‖basisDualRow W i‖≤(2:ℝ)^(k i)) :
    ‖u-realisedLeft X a‖≤ε ∧ ‖v-realisedRight W b‖≤ε := by
  let da:=a-W *ᵥ (fun j=>u j)
  let db:=b-(fun j=>star (v j)) ᵥ* X
  have E:=sign_reference_error (basisColumn X) (basisDualRow W) da (fun i=>star (db i)) k e ε ep mesh
    ac (fun i=>by simpa only [norm_star,db,Pi.sub_apply] using bc i) cols rows
  rw [←left_sum,←right_sum] at E
  have l : realisedLeft X da=realisedLeft X a-u:=by
    ext j
    simp [realisedLeft,da,Matrix.mulVec_sub,Matrix.mulVec_mulVec,xw]
  have r : realisedRight W db=realisedRight W b-v:=by
    ext j
    simp [realisedRight,db,Matrix.sub_vecMul,Matrix.vecMul_vecMul,xw,star_sub]
  rw [l,r] at E
  simpa only [norm_sub_rev u,norm_sub_rev v] using E

end NLARootBatch.Gather
end
