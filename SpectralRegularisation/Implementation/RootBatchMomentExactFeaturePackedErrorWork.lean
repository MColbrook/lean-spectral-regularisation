module

public import SpectralRegularisation.Implementation.RootBatchMomentPackedErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- The features are exact field words. Gram mantissas have error twice
the mesh budget, and the packed matrix-vector multiplication has one budget. -/
theorem exact_feature_packed_moment_error {d : ℕ}
    (u v x : Fin d→ℂ) (G Gq : Fin d→Fin d→ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (hu : ∀ i,‖u i‖≤2) (hv : ∀ i,‖v i‖≤2)
    (eg : ∀ i j,‖Gq i j-G i j‖≤2*ε)
    (product : ∀ i,u i=0 ∨ ‖x i-(∑ j,Gq i j*v j)/8‖≤ε) :
    ‖(8:ℂ)*(∑ i,star (u i)*x i)-(∑ i,∑ j,star (u i)*G i j*v j)‖≤128*(d:ℝ)^2*ε := by
  by_cases empty : d=0
  · subst d;simp
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have term (i : Fin d) :
      ‖(8:ℂ)*star (u i)*x i-star (u i)*(∑ j,Gq i j*v j)‖≤16*ε := by
    rcases product i with zero|error
    · simp [zero];positivity
    · have identity : (8:ℂ)*star (u i)*x i-star (u i)*(∑ j,Gq i j*v j)=
          (8:ℂ)*star (u i)*(x i-(∑ j,Gq i j*v j)/8) := by ring
      calc
        _ = 8*‖u i‖*‖x i-(∑ j,Gq i j*v j)/8‖ := by rw [identity];simp [norm_mul]
        _ ≤ 8*2*ε := by gcongr;exact hu i
        _ = 16*ε := by ring
  have gramTerm (i j : Fin d) :
      ‖star (u i)*Gq i j*v j-star (u i)*G i j*v j‖≤8*ε := by
    have identity : star (u i)*Gq i j*v j-star (u i)*G i j*v j=
        star (u i)*(Gq i j-G i j)*v j := by ring
    calc
      _ = ‖u i‖*‖Gq i j-G i j‖*‖v j‖ := by rw [identity];simp [norm_mul]
      _ ≤ 2*(2*ε)*2 := by gcongr;exact hu i;exact eg i j;exact hv j
      _ = 8*ε := by ring
  let B := ∑ i,∑ j,star (u i)*Gq i j*v j
  let E := (8:ℂ)*(∑ i,star (u i)*x i)
  let A := ∑ i,∑ j,star (u i)*G i j*v j
  have expand : E-B=∑ i,((8:ℂ)*star (u i)*x i-star (u i)*(∑ j,Gq i j*v j)) := by
    simp only [E,B,Finset.mul_sum,Finset.sum_sub_distrib,mul_assoc]
  have computed : ‖E-B‖≤16*(d:ℝ)*ε := by
    rw [expand]
    calc
      _ ≤ ∑ i,‖(8:ℂ)*star (u i)*x i-star (u i)*(∑ j,Gq i j*v j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d,16*ε := Finset.sum_le_sum (fun i _=>term i)
      _ = 16*(d:ℝ)*ε := by simp;ring
  have rounded : ‖B-A‖≤8*(d:ℝ)^2*ε := by
    have expand' : B-A=∑ i,∑ j,(star (u i)*Gq i j*v j-star (u i)*G i j*v j) := by
      simp only [B,A,Finset.sum_sub_distrib]
    rw [expand']
    calc
      _ ≤ ∑ i,∑ j,‖star (u i)*Gq i j*v j-star (u i)*G i j*v j‖ := by
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>norm_sum_le _ _))
      _ ≤ ∑ _i : Fin d,∑ _j : Fin d,8*ε :=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>gramTerm i j))
      _ = 8*(d:ℝ)^2*ε := by simp;ring
  have square : (d:ℝ)≤(d:ℝ)^2 := by nlinarith
  have coefficient : 16*(d:ℝ)+8*(d:ℝ)^2≤128*(d:ℝ)^2 := by nlinarith
  change ‖E-A‖≤_
  calc
    _ = ‖(E-B)+(B-A)‖ := by congr 1;ring
    _ ≤ ‖E-B‖+‖B-A‖ := norm_add_le _ _
    _ ≤ 16*(d:ℝ)*ε+8*(d:ℝ)^2*ε := add_le_add computed rounded
    _ = (16*(d:ℝ)+8*(d:ℝ)^2)*ε := by ring
    _ ≤ 128*(d:ℝ)^2*ε := mul_le_mul_of_nonneg_right coefficient ε0
#print axioms exact_feature_packed_moment_error
end NLARootBatch.MomentConstruction
end
