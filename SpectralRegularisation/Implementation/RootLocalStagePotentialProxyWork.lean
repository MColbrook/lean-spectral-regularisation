module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Frobenius proxy geometry, reusing the accepted attributed rectangular
Frobenius-vector/triangle lemmas. The history is semantic current B/E data;
this module does not assert a physical local-loop history producer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

theorem frob_nonneg {n : ℕ} (A : CMatrix n) : 0≤frob A := Real.sqrt_nonneg _

theorem frob_zero (n : ℕ) : frob (0:CMatrix n)=0 := by
  simp [frob,frobeniusSquared]

theorem frob_add_le {n : ℕ} (A B : CMatrix n) : frob (A+B)≤frob A+frob B := by
  simpa only [frob,NLAStructuredCorrection.rectFrobeniusSquared_square] using
    NLAStructuredCorrection.rectFrobeniusSqrt_add_le A B

theorem frob_neg {n : ℕ} (A : CMatrix n) : frob (-A)=frob A := by
  simp only [frob,frobeniusSquared,Matrix.neg_apply,norm_neg]

theorem frobenius_smul {n : ℕ} (A : CMatrix n) (t : ℂ) :
    frobeniusSquared (t • A)=‖t‖^2*frobeniusSquared A := by
  simp only [frobeniusSquared,Matrix.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem frob_smul {n : ℕ} (A : CMatrix n) (t : ℂ) : frob (t • A)=‖t‖*frob A := by
  rw [frob,frobenius_smul,Real.sqrt_mul (sq_nonneg _)]
  simp only [Real.sqrt_sq_eq_abs,abs_norm,frob]

theorem frob_outer {n : ℕ} (u v : Fin n → ℂ) :
    frob (outerProduct u v)=‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖*
      ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := by
  have hs : frobeniusSquared (outerProduct u v)=
      (∑ i,‖u i‖^2)*(∑ j,‖v j‖^2) := by
    simp only [frobeniusSquared,outerProduct,norm_mul,norm_star,mul_pow,
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have hu := EuclideanSpace.norm_sq_eq (toLp 2 u : EuclideanSpace ℂ (Fin n))
  have hv := EuclideanSpace.norm_sq_eq (toLp 2 v : EuclideanSpace ℂ (Fin n))
  rw [frob,hs,← hu,← hv,Real.sqrt_mul (sq_nonneg _)]
  simp only [Real.sqrt_sq_eq_abs,abs_norm]

theorem operator_le_frob {n : ℕ} (A : CMatrix n) : ‖A‖≤frob A :=
  operatorNorm_le_frobeniusSqrt A

theorem proxy_prefix (p : Parameters) (N : ℕ) (history : ℕ → Point p.n)
    (Bseed : CMatrix p.n) (hB0 : (history 0).B=Bseed) (hE0 : (history 0).E=0)
    (hStep : ∀ j<N,frob (((history (j+1)).B-(history j).B)-
      ((history (j+1)).E-(history j).E)) ≤ eta p) :
    ∀ j≤N,proxyError Bseed (history j) ≤ (j:ℝ)*eta p := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [proxyError,hB0,hE0,frob,frobeniusSquared]
  | succ j ih =>
      intro hj
      have heq : (history (j+1)).B-Bseed-(history (j+1)).E=
          ((history j).B-Bseed-(history j).E)+
            (((history (j+1)).B-(history j).B)-((history (j+1)).E-(history j).E)) := by abel
      change frob ((history (j+1)).B-Bseed-(history (j+1)).E)≤((j+1:ℕ):ℝ)*eta p
      rw [heq]
      calc
        _ ≤ frob ((history j).B-Bseed-(history j).E)+
          frob (((history (j+1)).B-(history j).B)-((history (j+1)).E-(history j).E)) := frob_add_le _ _
        _ ≤ (j:ℝ)*eta p+eta p := add_le_add (ih (by omega)) (hStep j (by omega))
        _ = ((j+1:ℕ):ℝ)*eta p := by push_cast;ring

end NLARootLocalStagePotential
end
